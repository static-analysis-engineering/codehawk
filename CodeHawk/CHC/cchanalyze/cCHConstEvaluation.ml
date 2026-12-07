(* =============================================================================
   CodeHawk C Analyzer
   Author: Henny Sipma
   ------------------------------------------------------------------------------
   The MIT License (MIT)

   Copyright (c) 2026  Aarno Labs LLC

   Permission is hereby granted, free of charge, to any person obtaining a copy
   of this software and associated documentation files (the "Software"), to deal
   in the Software without restriction, including without limitation the rights
   to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
   copies of the Software, and to permit persons to whom the Software is
   furnished to do so, subject to the following conditions:

   The above copyright notice and this permission notice shall be included in all
   copies or substantial portions of the Software.

   THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
   IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
   FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
   AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
   LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
   OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
   SOFTWARE.
   ============================================================================= *)

(* chlib *)
open CHNumerical

(* chutil *)
open CHLogger

(* cchlib *)
open CCHBasicTypes
open CCHFileEnvironment
open CCHLibTypes
open CCHProofScaffolding

(* cchanalyze *)
open CCHSideEffect


(* Evaluation fails (no result) on anything outside the supported subset:
   a value that does not fit its integer type (no wrap-around is modeled), a
   read of a formal without a value, gotos into nested blocks, too many
   steps. *)
exception Unsupported of string

exception Return_value of numerical_t

exception Break_exc

exception Continue_exc

exception Goto_exc of int


let max_steps = 10000


let ikind_of (ty: typ): ikind option =
  match file_environment#get_type_unrolled ty with
  | TInt (ik, _) -> Some ik
  | TEnum (ename, _) ->
     (try Some (file_environment#get_enum ename).ekind with _ -> None)
  | _ -> None


(* the value, if it is representable in type ty (an integer type) *)
let in_type (ty: typ) (v: numerical_t): numerical_t =
  match ikind_of ty with
  | Some ik ->
     let lb = CCHTypesUtil.get_safe_lowerbound ik in
     let ub = CCHTypesUtil.get_safe_upperbound ik in
     if v#geq lb && v#leq ub then
       v
     else
       raise (Unsupported ("value " ^ v#toString ^ " out of range"))
  | None -> raise (Unsupported "not an integer type")


let bool_value (b: bool): numerical_t =
  if b then numerical_one else numerical_zero


class const_evaluator_t (fundec: fundec) =
object (self)

  val values: (int, numerical_t) Hashtbl.t = Hashtbl.create 7
  val types: (int, typ) Hashtbl.t = Hashtbl.create 7
  val mutable steps = 0

  initializer
    List.iter (fun (v: varinfo) -> Hashtbl.replace types v.vid v.vtype)
      (fundec.sdecls#get_formals @ fundec.sdecls#get_locals)

  method private step =
    begin
      steps <- steps + 1;
      if steps > max_steps then raise (Unsupported "too many steps")
    end

  method set_formal (n: int) (v: numerical_t) =
    match List.find_opt (fun (f: varinfo) -> f.vparam = n)
            fundec.sdecls#get_formals with
    | Some f -> Hashtbl.replace values f.vid (in_type f.vtype v)
    | None -> raise (Unsupported ("no formal " ^ (string_of_int n)))

  method private eval (e: exp): numerical_t =
    match e with
    | Const (CInt (i64, ik, _)) ->
       mkNumerical_big (CCHBasicUtil.cint_to_big i64 ik)
    | Const (CChr c) -> mkNumerical (Char.code c)
    | Const (CEnum (e1, _, _)) -> self#eval e1
    | Const _ -> raise (Unsupported "constant")
    | Lval (Var (_, vid), NoOffset) ->
       (match Hashtbl.find_opt values vid with
        | Some v -> v
        | None -> raise (Unsupported "variable without value"))
    | Lval _ -> raise (Unsupported "lvalue")
    | CastE (ty, e1) -> in_type ty (self#eval e1)
    | UnOp (Neg, e1, ty) -> in_type ty (self#eval e1)#neg
    | UnOp (LNot, e1, _) -> bool_value ((self#eval e1)#equal numerical_zero)
    | UnOp _ -> raise (Unsupported "unary operator")
    | BinOp (LAnd, e1, e2, _) ->
       if (self#eval e1)#equal numerical_zero then numerical_zero
       else bool_value (not ((self#eval e2)#equal numerical_zero))
    | BinOp (LOr, e1, e2, _) ->
       if not ((self#eval e1)#equal numerical_zero) then numerical_one
       else bool_value (not ((self#eval e2)#equal numerical_zero))
    | BinOp (op, e1, e2, ty) ->
       let v1 = self#eval e1 in
       let v2 = self#eval e2 in
       (match op with
        | PlusA -> in_type ty (v1#add v2)
        | MinusA -> in_type ty (v1#sub v2)
        | Mult -> in_type ty (v1#mult v2)
        | Div when not v2#is_zero -> in_type ty (v1#div_trunc v2)
        | Mod when not v2#is_zero -> in_type ty (v1#rem_trunc v2)
        | Lt -> bool_value (v1#lt v2)
        | Gt -> bool_value (v1#gt v2)
        | Le -> bool_value (v1#leq v2)
        | Ge -> bool_value (v1#geq v2)
        | Eq -> bool_value (v1#equal v2)
        | Ne -> bool_value (not (v1#equal v2))
        | _ -> raise (Unsupported "binary operator"))
    | Question (c, e1, e2, ty) ->
       if (self#eval c)#equal numerical_zero then in_type ty (self#eval e2)
       else in_type ty (self#eval e1)
    | _ -> raise (Unsupported "expression")

  method private exec_instr (i: instr) =
    match i with
    | Set ((Var (_, vid), NoOffset), e, _) ->
       (match Hashtbl.find_opt types vid with
        | Some ty -> Hashtbl.replace values vid (in_type ty (self#eval e))
        | None -> raise (Unsupported "assignment to non-local"))
    | VarDecl _ -> ()
    | _ -> raise (Unsupported "instruction")

  (* executes the statements of a block from position [start]; a goto to a
     statement of this block continues there *)
  method private exec_stmts (stmts: stmt list) (start: int) =
    let arr = Array.of_list stmts in
    let rec run (k: int) =
      if k < Array.length arr then
        let next =
          try
            begin
              self#exec_stmt arr.(k);
              Some (k + 1)
            end
          with
          | Goto_exc sid ->
             (match self#find_index arr sid with
              | Some j -> Some j
              | None -> raise (Goto_exc sid)) in
        match next with Some j -> run j | None -> ()
      else
        () in
    run start

  method private find_index (arr: stmt array) (sid: int): int option =
    let result = ref None in
    begin
      Array.iteri (fun i (s: stmt) ->
          if s.sid = sid && !result = None then result := Some i) arr;
      !result
    end

  method private exec_block (b: block) = self#exec_stmts b.bstmts 0

  method private exec_stmt (s: stmt) =
    begin
      self#step;
      match s.skind with
      | Instr l -> List.iter self#exec_instr l
      | Return (Some e, _) ->
         (match file_environment#get_type_unrolled fundec.svar.vtype with
          | TFun (rty, _, _, _) -> raise (Return_value (in_type rty (self#eval e)))
          | _ -> raise (Unsupported "function type"))
      | Return (None, _) -> raise (Unsupported "no return value")
      | Goto (sid, _) -> raise (Goto_exc sid)
      | Break _ -> raise Break_exc
      | Continue _ -> raise Continue_exc
      | If (c, b1, b2, _) ->
         if (self#eval c)#equal numerical_zero then self#exec_block b2
         else self#exec_block b1
      | Switch (e, b, _, _) ->
         let v = self#eval e in
         let matches (l: label) =
           match l with
           | Case (c, _) -> (self#eval c)#equal v
           | CaseRange (lo, hi, _) -> v#geq (self#eval lo) && v#leq (self#eval hi)
           | _ -> false in
         let is_default (l: label) = match l with Default _ -> true | _ -> false in
         let arr = Array.of_list b.bstmts in
         let find p =
           let r = ref None in
           begin
             Array.iteri (fun i (st: stmt) ->
                 if !r = None && List.exists p st.labels then r := Some i) arr;
             !r
           end in
         let start =
           match find matches with
           | Some i -> Some i
           | None -> find is_default in
         (match start with
          | Some i -> (try self#exec_stmts b.bstmts i with Break_exc -> ())
          | None -> ())
      | Loop (b, _, _, _) ->
         let rec iterate () =
           begin
             self#step;
             match (try self#exec_block b; `Next with
                    | Break_exc -> `Stop
                    | Continue_exc -> `Next) with
             | `Next -> iterate ()
             | `Stop -> ()
           end in
         iterate ()
      | Block b -> self#exec_block b
      | ComputedGoto _ | TryFinally _ | TryExcept _ ->
         raise (Unsupported "statement")
    end

  method run: numerical_t option =
    try
      begin
        self#exec_block fundec.sbody;
        None
      end
    with
    | Return_value v -> Some v
    | Unsupported msg ->
       begin
         log_diagnostics_result
           ~tag:"const evaluation"
           ~msg:fundec.svar.vname
           __FILE__ __LINE__
           ["not evaluated: " ^ msg];
         None
       end
    | Goto_exc _ | Break_exc | Continue_exc -> None

end


let evaluate_const_function
      (fundec: fundec) (args: (int * numerical_t) list): numerical_t option =
  if is_const_function fundec then
    try
      let ev = new const_evaluator_t fundec in
      begin
        List.iter (fun (n, v) -> ev#set_formal n v) args;
        ev#run
      end
    with
    | Unsupported _ -> None
  else
    None


(* the case constants of switch statements on (a cast of) formal n *)
let switch_case_values (fundec: fundec): (int * numerical_t) list =
  let formalno (e: exp): int option =
    let rec strip e = match e with CastE (_, e1) -> strip e1 | _ -> e in
    match strip e with
    | Lval (Var (_, vid), NoOffset) ->
       (match List.find_opt (fun (f: varinfo) -> f.vid = vid)
                fundec.sdecls#get_formals with
        | Some f -> Some f.vparam
        | None -> None)
    | _ -> None in
  let rec const_value (e: exp): numerical_t option =
    match e with
    | Const (CInt (i64, ik, _)) ->
       Some (mkNumerical_big (CCHBasicUtil.cint_to_big i64 ik))
    | Const (CEnum (e1, _, _)) -> const_value e1
    | CastE (_, e1) -> const_value e1
    | _ -> None in
  let acc = ref [] in
  let add (n: int) (v: numerical_t) =
    if not (List.exists (fun (m, w) -> m = n && w#equal v) !acc) then
      acc := (n, v) :: !acc in
  let rec block_cases (b: block) = List.iter stmt_cases b.bstmts
  and stmt_cases (s: stmt) =
    match s.skind with
    | Switch (e, b, _, _) ->
       begin
         (match formalno e with
          | Some n ->
             List.iter (fun (st: stmt) ->
                 List.iter (fun (l: label) ->
                     match l with
                     | Case (c, _) ->
                        (match const_value c with
                         | Some v -> add n v
                         | None -> ())
                     | _ -> ()) st.labels) b.bstmts
          | None -> ());
         block_cases b
       end
    | If (_, b1, b2, _) -> begin block_cases b1; block_cases b2 end
    | Loop (b, _, _, _) | Block b -> block_cases b
    | _ -> () in
  begin
    block_cases fundec.sbody;
    List.rev !acc
  end


let const_case_postconditions (fundec: fundec): xpredicate_t list =
  if is_const_function fundec then
    List.filter_map (fun (n, c) ->
        match evaluate_const_function fundec [(n, c)] with
        | Some v ->
           Some
             (XConditional
                (XRelationalExpr
                   (Eq, ArgValue (ParFormal n, ArgNoOffset), NumConstant c),
                 XRelationalExpr (Eq, ReturnValue, NumConstant v)))
        | None -> None) (switch_case_values fundec)
  else
    []


let record_const_case_guarantees (fundec: fundec) =
  match const_case_postconditions fundec with
  | [] -> ()
  | posts ->
     let fApi = proof_scaffolding#get_function_api fundec.svar.vname in
     List.iter (fun p ->
         begin
           log_diagnostics_result
             ~tag:"record_const_case_guarantees"
             ~msg:fundec.svar.vname
             __FILE__ __LINE__
             [CHPrettyUtil.pretty_to_string
                (CCHExternalPredicate.xpredicate_to_pretty p)];
           fApi#add_postcondition_guarantee p
         end) posts
