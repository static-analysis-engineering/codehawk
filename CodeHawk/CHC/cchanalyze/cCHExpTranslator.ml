(* =============================================================================
   CodeHawk C Analyzer
   Author: Henny Sipma
   ------------------------------------------------------------------------------
   The MIT License (MIT)

   Copyright (c) 2005-2019 Kestrel Technology LLC
   Copyright (c) 2020-2023 Henny B. Sipma
   Copyright (c) 2024-2026 Aarno Labs LLC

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
open CHCommon
open CHLanguage
open CHNumerical
open CHPretty

(* chutil *)
open CHLogger

(* xprlib *)
open Xprt
open XprTypes
open XprUtil
open Xsimplify

(* cchlib *)
open CCHBasicTypes
open CCHBasicUtil
open CCHContext
open CCHDictionary
open CCHLibTypes
open CCHTypesToPretty
open CCHTypesUtil
open CCHUtilities

(* cchpre *)
open CCHPreTypes

(* cchanalyze *)
open CCHAnalysisTypes
open CCHCommand

module TR = CHTraceResult
module B = Big_int_Z

let p2s = CHPrettyUtil.pretty_to_string
let x2p = XprToPretty.xpr_formatter#pr_expr
let x2s x = p2s (x2p x)
let e2s e = p2s (exp_to_pretty e)


let fenv = CCHFileEnvironment.file_environment


(* The memory variables of the object at [memref] + [off]
   represent the lvalue *e only if the target type of [e] is the type of
   the object at that offset; otherwise the access reinterprets the bytes of
   the object (C11 6.5p7, 6.2.6.1) and its value is not that of a memory
   variable. Returns the offset of the accessed object, normalized to the
   first element when [e] points to the first element of an array object
   (array-to-pointer conversion), or None. A void target type (a block write
   of the whole object) is accepted, and so is any access to external memory
   whose base pointer has type void * (its type is not known in this
   function). Remaining gap: two accesses of different types through the
   same void * base map to the same memory variables. *)
let consistent_access_offset
    (fdecls: cfundeclarations_int)
    (e: exp)
    (memref: memory_reference_int)
    (off: offset): offset option =
  let unroll = fenv#get_type_unrolled in
  let same t1 t2 = CCHTypesCompare.typ_compare (unroll t1) (unroll t2) = 0 in
  match type_of_exp fdecls e with
  | Ok ptrtype ->
     (match unroll ptrtype with
      | TPtr (tgttype, _) ->
         (match unroll tgttype with
          | TVoid _ -> Some off
          | _ when memref#has_external_base
                   && (match unroll memref#get_type with
                       | TVoid _ -> true | _ -> false) ->
             (* external memory of unknown type (reached through a void
                pointer): its type is given by the access *)
             Some off
          | _ ->
             let objtype = type_of_offset fdecls memref#get_type off in
             if same tgttype objtype then
               Some off
             else
               (match unroll objtype with
                | TArray (elttype, _, _) when same tgttype elttype ->
                   Some (add_offset off (mk_constant_index_offset numerical_zero))
                | _ -> None))
      | _ -> None)
  | Error _ -> None


class num_exp_translator_t
        (env:c_environment_int)
        (orakel:orakel_int):exp_translator_int =
object (self)

  val mutable context = mk_program_context ()
  val fdecls = env#get_fdecls

  (* Commands (in reverse order) that compute the C value of the integer
     operations and conversions in the expression being translated, if code
     is requested (translate_exp_with_code); None otherwise. *)
  val mutable code_acc: c_cmd_t list option = None

  method translate_exp (ctxt:program_context_int) (e:exp):xpr_t =
    begin
      context <- ctxt;
      code_acc <- None;
      simplify_xpr (self#translate_expr e)
    end

  method translate_exp_with_code
           (ctxt:program_context_int) (e:exp): c_cmd_t list * xpr_t =
    let _ = context <- ctxt in
    let _ = code_acc <- Some [] in
    let x =
      try
        simplify_xpr (self#translate_expr e)
      with
      | exn -> begin code_acc <- None; raise exn end in
    let code = match code_acc with Some l -> List.rev l | None -> [] in
    begin
      code_acc <- None;
      (code, x)
    end

  (* [x] is the mathematical value of the integer expression [e]; returns an
     expression for its C value: [x] itself if they coincide on every
     execution, the reduced constant if [x] is constant, a temporary
     holding the corrected value if code is requested, and an unknown value
     otherwise. *)
  method private integer_semantics (e:exp) (x:xpr_t):xpr_t =
    match CCHIntegerSemantics.get_correction env context e with
    | None -> x
    | Some c ->
       match x with
       | XConst (IntConst n) ->
          num_constant_expr (CCHIntegerSemantics.fold_constant c n)
       | XConst XRandom -> x
       | _ ->
          match code_acc with
          | None -> random_constant_expr
          | Some acc ->
             let tmpProvider = fun () -> env#mk_num_temp in
             let cstProvider = fun (n:numerical_t) -> env#mk_num_constant n in
             let tmp = env#mk_num_temp in
             let (xcode, numExp) = xpr2numexpr tmpProvider cstProvider x in
             let cmds =
               [xcode; make_c_cmd (ASSIGN_NUM (tmp, numExp))]
               @ (CCHIntegerSemantics.correction_code env tmp c) in
             begin
               code_acc <- Some (List.rev_append cmds acc);
               XVar tmp
             end

  method translate_lhs (ctxt:program_context_int) (lval:lval):variable_t =
    begin context <- ctxt; self#translate_lval lval end

  method private translate_const_expr (c:constant) (t:typ):xpr_t =
    let logmsg () = () in
    match c with
    | CInt (i64, ik, _) ->
      num_constant_expr (mkNumerical_big (CCHBasicUtil.cint_to_big i64 ik))
    | CChr c -> num_constant_expr (mkNumerical_big (char_const_to_big c))
    | CStr s -> XVar (env#mk_string_address s NoOffset t)
    | _ -> begin logmsg ();  random_constant_expr end

  method private translate_variable_expr (lval:lval) (_typ:typ):xpr_t =
    let lvar = self#translate_lval lval in
    if env#has_constant_offset lvar then
      match orakel#get_external_value context (XVar lvar) with
      | Some vx -> vx
      | _ -> XVar lvar
    else
      (* A variable with a non-constant offset (e.g., incs[hp]) stands for
         more than one memory location: using it as a value would
         make two reads of different elements equal, and a condition on one
         element (incs[hp] >= bigN at a loop exit) would hold for every
         element, also after hp changes. Writes to such an lval abstract all
         variables with the same base (num_assignment_translator). *)
      random_constant_expr

  method private translate_expr (x:exp):xpr_t =
    TR.tfold
      ~ok:(fun ftype ->
        match x with
        | Const c -> self#translate_const_expr c ftype
        | CastE (TPtr _, e) when exp_is_zero e -> zero_constant_expr
        | CastE (TInt _, CastE (TPtr _,e)) when exp_is_zero e -> zero_constant_expr
        | Lval lval -> self#translate_variable_expr lval ftype
        | SizeOf t -> size_of_type fdecls t
        | SizeOfE e -> size_of_exp_type fdecls e
        | SizeOfStr s ->
           let (_, _, len) = mk_constantstring s in int_constant_expr len
        | BinOp (op, x1, x2, ty) ->
           self#integer_semantics x (self#translate_binop_expr op x1 x2 ty)
        | UnOp (op, x1, _) ->
           self#integer_semantics x (self#translate_unop_expr op x1)
        | CastE (_, e) -> self#integer_semantics x (self#translate_expr e)
        | AddrOf lval
	  | StartOf lval -> self#translate_address lval ftype
        | CnApp ("ntp", [Some (Const (CStr s))],_)
          | CnApp ("ntp", [Some (CastE (_, Const (CStr s)))], _) ->
           XConst (IntConst (mkNumerical (String.length s)))
        | _ ->
           begin
             log_diagnostics_result
               ~tag:"translate_expr"
               ~msg:env#get_functionname
               __FILE__ __LINE__
               ["Not handled: " ^ (e2s x)];
             random_constant_expr
           end)
      ~error:(fun e ->
        begin
          log_error_result
            ~tag:"translate_expr"
            ~msg:env#get_functionname
            __FILE__ __LINE__
            ["x: " ^ (e2s x); (String.concat "; " e)];
          random_constant_expr
        end)
      (type_of_exp fdecls x)

  method private externalize_offset offset =
    let default = CnApp ("variable-index", [], TInt (IInt, [])) in
    let externalize_exp e =
      match self#translate_expr e with
      | XConst (IntConst n) -> make_constant_exp n
      | _ -> default in
    match offset with
    | NoOffset -> NoOffset
    | Field (f, o) -> Field (f, self#externalize_offset o)
    | Index (e, o) -> Index (externalize_exp e, self#externalize_offset o)

  method private type_inconsistent_access (lval: lval): variable_t =
    let _ =
      log_diagnostics_result
        ~tag:"translate_lval:type-inconsistent access"
        ~msg:env#get_functionname
        __FILE__ __LINE__
        ["lval: " ^ (p2s (lval_to_pretty lval))] in
    env#mk_temp NUM_VAR_TYPE

  method private translate_lval (lval: lval): variable_t =
    let _ =
      log_diagnostics_result
        ~tag:"translate_lval"
        ~msg:env#get_functionname
        __FILE__ __LINE__
        ["lval: " ^ (p2s (lval_to_pretty lval))] in
    match lval with
    | (Var (_, vid),offset) when vid > 0 ->
       TR.tfold
         ~ok:(fun vinfo ->
           let eoffset = self#externalize_offset offset in
           let otype = type_of_offset env#get_fdecls vinfo.vtype offset in
           if vinfo.vaddrof && vinfo.vglob then
             env#mk_global_memory_variable vinfo eoffset otype NUM_VAR_TYPE
           else if vinfo.vaddrof then
             env#mk_stack_memory_variable vinfo eoffset otype NUM_VAR_TYPE
           else
             env#mk_program_var vinfo eoffset NUM_VAR_TYPE)
         ~error:(fun err ->
           begin
             log_error_result
               ~tag:"translate_lval"
               ~msg:env#get_functionname
               __FILE__ __LINE__
               ["lval: " ^ (p2s (lval_to_pretty lval));
                String.concat ", " err];
             env#mk_temp NUM_VAR_TYPE
           end)
         (env#get_varinfo vid)
    | (Var _, _) ->
       let _ =
         log_diagnostics_result
           ~tag:"translate_lval:Var"
           ~msg:env#get_functionname
           __FILE__ __LINE__
           ["lval: " ^ (p2s (lval_to_pretty lval))] in
       env#mk_temp NUM_VAR_TYPE
    | (Mem e, offset) ->
       match self#translate_exp context e with
       | XVar v when env#is_memory_address v ->
          let (memref, moffset) = env#get_memory_address v in
          (match consistent_access_offset fdecls e memref moffset with
           | Some moffset ->
              let resultv =
                env#mk_memory_variable
                  memref#index (add_offset moffset offset) NUM_VAR_TYPE in
              let _ =
                log_diagnostics_result
                  ~tag:"translate_lval:Mem:memory_address"
                  ~msg:env#get_functionname
                  __FILE__ __LINE__
                  ["e: " ^ (p2s (exp_to_pretty e));
                   "offset: " ^ (p2s (offset_to_pretty offset));
                   "resultv: " ^ (p2s (resultv#toPretty))] in
              resultv
           | None -> self#type_inconsistent_access lval)
       | XVar v when (env#is_initial_value v || env#is_function_return_value v) ->
          let resultv =
            (match type_of_exp fdecls e with
             | Ok (TPtr (t, _)) ->
                env#mk_base_address_memory_variable v offset t NUM_VAR_TYPE
             | Error e ->
                begin
                  log_error_result
                    ~tag:"translate_lval"
                    ~msg:env#get_functionname
                    __FILE__ __LINE__
                    ["lval: " ^ (p2s (lval_to_pretty lval));
                     (String.concat ", " e)];
                  env#mk_temp NUM_VAR_TYPE
                end
             | _ ->
                env#mk_temp NUM_VAR_TYPE) in
          let _ =
            log_diagnostics_result
              ~tag:"translate_lval"
              ~msg:env#get_functionname
              __FILE__ __LINE__
              ["v: " ^ (p2s v#toPretty);
               "resultv: " ^ (p2s resultv#toPretty)] in
          resultv
       | XVar _ ->
          let _ =
            log_diagnostics_result
              ~tag:"translate_lval:Mem:Var"
              ~msg:env#get_functionname
              __FILE__ __LINE__
              ["lval: " ^ (p2s (lval_to_pretty lval))] in
          env#mk_temp NUM_VAR_TYPE
       | XOp (XPlus, [XVar base; XConst (IntConst n)])
            when (env#is_initial_value base || env#is_function_return_value base) ->
          let ioffset = CCHTypesUtil.mk_constant_index_offset n in
          let resultv =
            (match type_of_exp fdecls e with
             | Ok (TPtr (t, _)) ->
                env#mk_base_address_memory_variable
                  base (add_offset ioffset offset) t NUM_VAR_TYPE
             | Error e ->
                begin
                  log_error_result
                    ~tag:"translate_lval"
                    ~msg:env#get_functionname
                    __FILE__ __LINE__
                    ["lval: " ^ (p2s (lval_to_pretty lval));
                     (String.concat ", " e)];
                  env#mk_temp NUM_VAR_TYPE
                end
             | _ ->
                raise
                  (CCHFailure
                     (LBLOCK [STR "Unexpected type in dereference"]))) in
          let _ =
            log_diagnostics_result
              ~tag:"translate_lval:index"
              ~msg:env#get_functionname
              __FILE__ __LINE__
              ["base: " ^ (p2s base#toPretty);
               "ioff: " ^ n#toString;
               "resultv: " ^ (p2s resultv#toPretty)] in
          resultv

       | XOp (XPlus, [XVar base; XConst (IntConst n)])
            when env#is_memory_address base ->
          let (memref, memoff) = env#get_memory_address base in
          (* pointer arithmetic moves within the innermost array (in units of
             the pointer's target type): shift the last constant index of the
             address rather than appending an index. *)
          let accessoff =
            match shift_last_index memoff n with
            | Some off -> consistent_access_offset fdecls e memref off
            | None -> None in
          (match accessoff with
           | Some shiftedoff ->
              let v =
                env#mk_memory_variable memref#index
                  (add_offset shiftedoff offset) NUM_VAR_TYPE in
              let _ =
                log_diagnostics_result
                  ~tag:"translate_lval"
                  ~msg:env#get_functionname
                  __FILE__ __LINE__
                  ["base: " ^ (p2s base#toPretty);
                   "ioff: " ^ n#toString;
                   "v: " ^ (p2s v#toPretty)] in
              v
           | _ -> self#type_inconsistent_access lval)
       | mem_e ->
          let _ =
            log_diagnostics_result
              ~tag:"translate_lval:Mem"
              ~msg:env#get_functionname
              __FILE__ __LINE__
              ["lval: " ^ (p2s (lval_to_pretty lval));
               "mem_e: " ^ (x2s mem_e)] in
          env#mk_temp NUM_VAR_TYPE

  method private translate_unop_expr op x =
    match op with
    | Neg -> XOp (XNeg, [self#translate_expr x])
    | BNot -> XOp (XBNot, [self#translate_expr x])
    | LNot when TR.tfold_default is_pointer_type false (type_of_exp fdecls x) ->
      XOp (XEq, [self#translate_expr x; XConst (IntConst numerical_zero)])
    | LNot -> XOp (XLNot, [self#translate_expr x])

  method private translate_address lval ftype:xpr_t =
    let vmgr = env#get_variable_manager in
    match lval with
    | (Var (_, vid),offset) when vid > 0 ->
       TR.tfold
         ~ok:(fun vinfo ->
           if vinfo.vglob then
             XVar (env#mk_global_address_value vinfo offset ftype)
           else
             XVar (env#mk_stack_address_value vinfo offset ftype))
         ~error:(fun err ->
           begin
             log_error_result
               ~tag:"translate_address"
               ~msg:env#get_functionname
               __FILE__ __LINE__
               ["lval: " ^ (p2s (lval_to_pretty lval));
                String.concat ", " err];
             random_constant_expr
           end)
       (env#get_varinfo vid)
    | (Var _, _) -> random_constant_expr
    | (Mem e, offset) ->
       let memxpr = self#translate_expr e in
       begin
         match memxpr with
         | XVar v when env#is_initial_value v || env#is_function_return_value v ->
            TR.tfold
            ~ok:(fun memtype ->
              let memref = vmgr#memrefmgr#mk_external_reference v memtype in
              XVar (env#mk_memory_address_value memref#index offset))
            ~error:(fun e ->
              begin
                log_error_result
                  ~tag:"translate_address"
                  ~msg:env#get_functionname
                  __FILE__ __LINE__
                  ["lval: " ^ (p2s (lval_to_pretty lval));
                   String.concat ", " e];
                random_constant_expr
              end)
            (get_pointer_expr_target_type fdecls e)
         | XVar v when env#is_memory_address v ->
            let (memref, moffset) = env#get_memory_address v in
            let addrv =
              env#mk_memory_address_value
                memref#index (add_offset moffset offset) in
            XVar addrv
         | _ ->
            begin
              log_diagnostics_result
                ~tag:"translate_address"
                ~msg:env#get_functionname
                __FILE__ __LINE__
                ["lval: " ^ (p2s (lval_to_pretty lval)) ^ " not handled"];
              random_constant_expr
            end
       end

  (* e1 >> k, with [x] the value of e1, [p] = 2^k, 0 <= k < N, and [ty] the
     promoted type of e1: the value is floor (x / 2^k) (C11 6.5.7p5; for
     negative signed e1 GCC's arithmetic shift); see
     CCHIntegerSemantics.shiftright_code. *)
  method private translate_shiftright
                   (x:xpr_t) (p:numerical_t) (ty:typ):xpr_t =
    let is_unsigned = Option.is_some (CCHIntegerSemantics.unsigned_ikind ty) in
    match x with
    | _ when p#equal numerical_one -> x
    | XConst (IntConst a) ->
       (* div_big_int: remainder in [0, p-1], so the quotient is the floor *)
       num_constant_expr (a#div p)
    | XConst _ -> random_constant_expr
    | _ ->
       match code_acc with
       | Some acc ->
          let tmpProvider = fun () -> env#mk_num_temp in
          let cstProvider = fun (n:numerical_t) -> env#mk_num_constant n in
          let tmpx = env#mk_num_temp in
          let tmp = env#mk_num_temp in
          let (xcode, numExp) = xpr2numexpr tmpProvider cstProvider x in
          let cmds =
            [xcode; make_c_cmd (ASSIGN_NUM (tmpx, numExp))]
            @ (CCHIntegerSemantics.shiftright_code env tmp (XVar tmpx) p ty) in
          begin
            code_acc <- Some (List.rev_append cmds acc);
            XVar tmp
          end
       | None ->
          (* XDiv is C division: equal to floor (x / p) only if x >= 0 *)
          if is_unsigned then
            XOp (XDiv, [x; num_constant_expr p])
          else
            random_constant_expr

  (* e1 % e2, with [x] the value of e1, [y] the value of e2, and [ty] the
     type of the operation: the C remainder (C11 6.5.5p6), with the sign of
     e1; see CCHIntegerSemantics.remainder_code. XMod is the Euclidean
     remainder: it coincides with % only for non-negative operands. *)
  method private translate_remainder (x:xpr_t) (y:xpr_t) (ty:typ):xpr_t =
    let is_unsigned = Option.is_some (CCHIntegerSemantics.unsigned_ikind ty) in
    match (x, y) with
    | (_, XConst (IntConst b)) when b#is_zero ->
       random_constant_expr    (* undefined, C11 6.5.5p5 *)
    | (XConst (IntConst a), XConst (IntConst b)) ->
       num_constant_expr (a#rem_trunc b)
    | (_, XConst (IntConst b)) when b#abs#equal numerical_one ->
       zero_constant_expr
    | (_, XConst (IntConst b)) ->
       let m = b#abs#sub numerical_one in
       (match code_acc with
        | Some acc ->
           let tmpProvider = fun () -> env#mk_num_temp in
           let cstProvider = fun (n:numerical_t) -> env#mk_num_constant n in
           let tmpx = env#mk_num_temp in
           let tmp = env#mk_num_temp in
           let (xcode, numExp) = xpr2numexpr tmpProvider cstProvider x in
           let cmds =
             [xcode; make_c_cmd (ASSIGN_NUM (tmpx, numExp))]
             @ (CCHIntegerSemantics.remainder_code env tmp (XVar tmpx) m ty) in
           begin
             code_acc <- Some (List.rev_append cmds acc);
             XVar tmp
           end
        | None ->
           let lb = if is_unsigned then numerical_zero else m#neg in
           XOp (XNumRange, [num_constant_expr lb; num_constant_expr m]))
    | _ when is_unsigned ->
       (match code_acc with
        | Some acc ->
           (* unsigned e1 % e2 with a non-constant e2 (C11 6.5.5p6):
              0 <= r <= e1 and r < e2 if e2 != 0. e2 == 0 is undefined
              (6.5.5p5) and reported by the not-zero proof obligation on e2.
              The two cases are separate branches: a basic block is a
              transaction, analyzed forward-backward in the non-relational
              domains, and an unconditional r < e2 would refine e2 >= 1
              backward, at the location of the not-zero proof obligation
              itself (circular). In the undefined case r is 0, which keeps
              the bounds of r after the join (the behavior after the
              undefined operation is not modeled). The domains cannot derive
              r < e2 from XMod. *)
           let tmpProvider = fun () -> env#mk_num_temp in
           let cstProvider = fun (n:numerical_t) -> env#mk_num_constant n in
           let tmp = env#mk_num_temp in
           let t = XVar tmp in
           let guard (b: xpr_t) =
             let (code, bExp) = xpr2boolexpr tmpProvider cstProvider b in
             [code; make_c_cmd (make_assert bExp)] in
           let zero_case =
             (guard (XOp (XEq, [y; zero_constant_expr])))
             @ [make_c_cmd (ASSIGN_NUM (tmp, NUM (numerical_zero)))] in
           let nonzero_case =
             (guard (XOp (XGe, [y; one_constant_expr])))
             @ ((make_c_cmd (ABSTRACT_VARS [tmp]))
                :: ((guard (XOp (XGe, [t; zero_constant_expr])))
                    @ (guard (XOp (XLe, [t; x])))
                    @ (guard (XOp (XLt, [t; y]))))) in
           let cmds = [make_c_branch [zero_case; nonzero_case]] in
           begin
             code_acc <- Some (List.rev_append cmds acc);
             XVar tmp
           end
        | None -> XOp (XMod, [x; y]))
    | _ -> random_constant_expr

  method private translate_binop_expr op x1 x2 ty =
    (* let ty = fenv#get_type_unrolled ty in *)
    let result = match op with
      | Shiftlt when
             Option.is_some (CCHIntegerSemantics.unsigned_shift_factor x2 ty) ->
         (* unsigned e1 << k, 0 <= k < N: mathematical value e1 * 2^k (the
            reduction modulo 2^N is applied by integer_semantics) *)
         let p = Option.get (CCHIntegerSemantics.unsigned_shift_factor x2 ty) in
         XOp (XMult, [self#translate_expr x1; num_constant_expr p])
      (* | PlusA when CCHBasicUtil.exp_is_zero x2 -> (self#translate_expr x1) *)
      | PlusA -> XOp (XPlus, [self#translate_expr x1; self#translate_expr x2])
      | MinusA -> XOp (XMinus, [self#translate_expr x1; self#translate_expr x2])
      | Mult -> XOp (XMult, [self#translate_expr x1; self#translate_expr x2])
      | Div -> XOp (XDiv, [self#translate_expr x1; self#translate_expr x2])
      | PlusPI
      | IndexPI ->
	 (* let targetTyp = match ty with
	   | (TPtr (tty, _)) -> tty
	   | _ ->
              raise
                (CCHFailure
		   (LBLOCK [
                        STR "Application of PlusPI to non-pointer type: ";
		        typ_to_pretty ty])) in
	 let elementSize = size_of_type fdecls targetTyp in
         let offsetx = XOp (XMult, [elementSize; self#translate_expr x2]) in *)
         let offsetx = self#translate_expr x2 in
	 XOp (XPlus, [self#translate_expr x1; offsetx])
      | MinusPP ->
	begin
	  match TR.tmap fenv#get_type_unrolled (type_of_exp fdecls x1) with
	  | Ok (TPtr (elTy,_)) ->
	     let elementSize = size_of_type fdecls elTy in
             let xdiff =
               XOp (XMinus, [self#translate_expr x1; self#translate_expr x2]) in
	     XOp (XDiv, [xdiff; elementSize])
          | Error e ->
             begin
               log_error_result
                 ~tag:"translate_binop_expr"
                 ~msg:env#get_functionname
                 __FILE__ __LINE__
                 ["Unable to determine type of " ^ (e2s x1);
                  String.concat ", " e];
               raise
                 (CCHFailure
                    (LBLOCK [
                         STR ("Unable to determine type of " ^ (e2s x1));
                         STR " in MinusPP"]))
             end
	  | Ok t ->
             raise
               (CCHFailure
		  (LBLOCK [
                       STR "Application of MinusPP to non-pointer type: ";
		       typ_to_pretty t]))
	end
      | MinusPI ->
	 (* let elementSize = size_of_type fdecls ty in *)
         (* let offsetx = XOp (XMult, [elementSize; self#translate_expr x2]) in *)
         let offsetx = self#translate_expr x2 in
	 XOp (XMinus, [self#translate_expr x1; offsetx])
      | Mod ->
         self#translate_remainder
           (self#translate_expr x1) (self#translate_expr x2) ty
      | Shiftlt -> XOp (XShiftlt, [self#translate_expr x1; self#translate_expr x2])
      | Shiftrt ->
         (match self#translate_expr x2 with
          | XConst (IntConst k) ->
             (match CCHIntegerSemantics.shift_factor k ty with
              | Some p -> self#translate_shiftright (self#translate_expr x1) p ty
              | None -> random_constant_expr)   (* undefined, C11 6.5.7p3 *)
          | _ -> random_constant_expr)
      | BAnd -> XOp (XBAnd, [self#translate_expr x1; self#translate_expr x2])
      | BOr -> XOp (XBOr, [self#translate_expr x1; self#translate_expr x2])
      | BXor -> XOp (XBXor, [self#translate_expr x1; self#translate_expr x2])
      | LAnd -> XOp (XLAnd, [self#translate_expr x1; self#translate_expr x2])
      | LOr -> XOp (XLOr, [self#translate_expr x1; self#translate_expr x2])
      | Lt -> XOp (XLt, [self#translate_expr x1; self#translate_expr x2])
      | Gt -> XOp (XGt, [self#translate_expr x1; self#translate_expr x2])
      | Le -> XOp (XLe, [self#translate_expr x1; self#translate_expr x2])
      | Ge -> XOp (XGe, [self#translate_expr x1; self#translate_expr x2])
      | Ne -> XOp (XNe, [self#translate_expr x1; self#translate_expr x2])
      | Eq -> XOp (XEq, [self#translate_expr x1; self#translate_expr x2]) in
    simplify_xpr result

  method translate_condition context c =
    let tmpProvider = (fun () -> env#mk_num_temp) in
    let cstProvider = (fun (n:numerical_t) -> env#mk_num_constant n) in
    let make_assume (x:xpr_t) =
      let trivial b = match b with TRUE | RANDOM -> true | _ -> false in
      let (code,bExp) =
	    let skip = make_c_nop () in
	    if Xprt.is_zero x then (skip,FALSE)
	    else if Xprt.is_one x then (skip,TRUE)
	    else match x with
	    | XOp (XLNot, [y]) when Xprt.is_one y -> (skip,FALSE)
	| _ -> xpr2boolexpr tmpProvider cstProvider x in
    let assume =
      if trivial bExp then make_c_nop () else make_c_cmd (make_assert bExp) in
      make_c_cmd_block [code; assume] in
    (* e != 0 for an unsigned integer e is e >= 1: the value of e is
       non-negative (C11 6.2.5p9; the translated value is the C value, see
       CCHIntegerSemantics), and e >= 1 is convex, so that the numerical
       domains can use it. Not for a conversion of a pointer to an integer
       (CIL compares pointers as (unsigned long) p != 0): the numerical value
       of a pointer is not the value of the conversion (implementation-
       defined, C11 6.3.2.3p6). *)
    let unsigned_ne_zero (x: exp): exp =
      let rec is_zero_const e =
        match e with
        | Const (CInt (i64, _, _)) -> i64 = Int64.zero
        | CastE (_, e1) -> is_zero_const e1
        | _ -> false in
      let rec integer_operand e =
        match e with
        | CastE (t, e1) ->
           (match fenv#get_type_unrolled t with
            | TInt _ -> integer_operand e1
            | _ -> false)
        | _ ->
           (match TR.to_option (type_of_exp fdecls e) with
            | Some t ->
               (match fenv#get_type_unrolled t with
                | TInt _ -> true
                | _ -> false)
            | None -> false) in
      let is_unsigned e =
        TR.tfold_default is_unsigned_integral_type false (type_of_exp fdecls e)
        && integer_operand e in
      let one e =
        match TR.to_option (type_of_exp fdecls e) with
        | Some t ->
           (match fenv#get_type_unrolled t with
            | TInt (ik, _) -> Some (Const (CInt (Int64.one, ik, None)))
            | _ -> None)
        | None -> None in
      match x with
      | BinOp (Ne, e1, e2, t) when is_zero_const e2 && is_unsigned e1 ->
         (match one e1 with Some c1 -> BinOp (Ge, e1, c1, t) | None -> x)
      | BinOp (Ne, e1, e2, t) when is_zero_const e1 && is_unsigned e2 ->
         (match one e2 with Some c1 -> BinOp (Ge, e2, c1, t) | None -> x)
      | _ -> x in
    let notc = match c with
      | BinOp (Eq, e1, e2, t) -> BinOp (Ne, e1, e2, t)
      | BinOp (Ne, e1, e2, t) -> BinOp (Eq, e1, e2, t)
      | BinOp (Ge, e1, e2, t) -> BinOp (Lt, e1, e2, t)
      | BinOp (Gt, e1, e2, t) -> BinOp (Le, e1, e2, t)
      | BinOp (Le, e1, e2, t) -> BinOp (Gt, e1, e2, t)
      | BinOp (Lt, e1, e2, t) -> BinOp (Ge, e1, e2, t)
      | UnOp (LNot, e,_) -> e
      | _ ->
         TR.tfold
           ~ok:(fun t -> UnOp (LNot, c, t))
           ~error:(fun e ->
             begin
               log_error_result
                 ~tag:"translate_condition"
                 ~msg:env#get_functionname
                 __FILE__ __LINE__
                 ["c: " ^ (e2s c);
                  String.concat ", " e];
               raise
                 (CCHFailure
                    (LBLOCK [
                         STR ("Error in translating condition " ^ (e2s c));
                         STR (String.concat ", " e)]))
             end)
           (type_of_exp fdecls c) in
    let c = unsigned_ne_zero c in
    let notc = unsigned_ne_zero notc in
    let _ = env#start_transaction in
    let (then_code, then_expr) = self#translate_exp_with_code context c in
    let then_assert = then_code @ [make_assume then_expr] in
    let (tmps, constantAssigns) = env#end_transaction in
    let constantAssigns = List.map make_c_cmd constantAssigns in
    let then_cond =
      make_labeled_transaction
        env#get_current_stmt_id tmps (constantAssigns @ then_assert) in
    let _ = env#start_transaction in
    let (else_code, else_expr) = self#translate_exp_with_code context notc in
    let else_assert = else_code @ [make_assume else_expr] in
    let (tmps,constantAssigns) = env#end_transaction in
    let constantAssigns = List.map make_c_cmd constantAssigns in
    let else_cond =
      make_labeled_transaction
        env#get_current_stmt_id tmps (constantAssigns @ else_assert ) in
    (then_cond,else_cond)

end


class sym_pointersets_exp_translator_t
        (env:c_environment_int)
        (orakel:orakel_int):exp_translator_int =
object (self)

  val mutable context = mk_program_context ()
  val memregmgr = env#get_variable_manager#memregmgr
  val fdecls = env#get_fdecls

  method private dmsg (ctxt: program_context_int): string =
    env#get_functionname ^ ":" ^ ctxt#to_string

  (* --------------------------- lhs translation ---------------------------- *)

  method translate_lhs (ctxt:program_context_int) (lval:lval):variable_t =
    begin context <- ctxt; self#translate_lhs_lval lval end

  method private externalize_offset offset =
    let default = CnApp ("variable-index",[],TInt (IInt,[])) in
    let externalize_exp e =
      match self#translate_lhs_expr e with
      | XConst (IntConst n) -> make_constant_exp n
      | _ -> default in
    match offset with
    | NoOffset -> NoOffset
    | Field (f, o) -> Field (f,self#externalize_offset o)
    | Index (e, o) -> Index (externalize_exp e, self#externalize_offset o)

  method private translate_lhs_lval (lval:lval) =
    match lval with
    | (Var (_, vid),offset) when vid > 0 ->
       TR.tfold
         ~ok:(fun vinfo ->
           let eoffset = self#externalize_offset offset in
           let otype = type_of_offset env#get_fdecls vinfo.vtype offset in
           if vinfo.vaddrof && vinfo.vglob then
             env#mk_global_memory_variable vinfo eoffset otype SYM_VAR_TYPE
           else if vinfo.vaddrof then
             env#mk_stack_memory_variable vinfo eoffset otype SYM_VAR_TYPE
           else
             env#mk_program_var vinfo eoffset SYM_VAR_TYPE)
         ~error:(fun err ->
           begin
             log_error_result
               ~tag:"translate_lhs_lval"
               ~msg:env#get_functionname
               __FILE__ __LINE__
               ["lval: " ^ (p2s (lval_to_pretty lval));
                String.concat ", " err];
             env#mk_temp SYM_VAR_TYPE
           end)
         (env#get_varinfo vid)
    | (Var _, _) -> env#mk_temp SYM_VAR_TYPE
    | (Mem e, offset) ->
       match self#translate_lhs_expr e with
       | XVar v when env#is_memory_address v ->
          let (memref,moffset) = env#get_memory_address v in
          (match consistent_access_offset fdecls e memref moffset with
           | Some moffset ->
              env#mk_memory_variable
                memref#index (add_offset moffset offset) SYM_VAR_TYPE
           | None -> env#mk_temp SYM_VAR_TYPE)
       | _ ->
          env#mk_temp SYM_VAR_TYPE

  method private translate_lhs_const_expr (c:constant) (t:typ):xpr_t =
    let logmsg () = () in
    match c with
    | CInt (i64, ik, _) ->
      num_constant_expr (mkNumerical_big (CCHBasicUtil.cint_to_big i64 ik))
    | CChr c -> num_constant_expr (mkNumerical_big (char_const_to_big c))
    | CStr s -> XVar (env#mk_string_address s NoOffset t)
    | _ ->
       begin
         logmsg ();
         random_constant_expr
       end

  method private translate_lhs_variable_expr (lval:lval) (_typ:typ):xpr_t =
    let lvar = self#translate_lhs_lval lval in
    if env#has_constant_offset lvar then
      match orakel#get_external_value context (XVar lvar) with
      | Some vx -> vx
      | _ -> XVar lvar
    else
      (* non-constant offset: more than one location *)
      random_constant_expr

  method private translate_lhs_expr (x:exp):xpr_t =
    try
      TR.tfold
        ~ok:(fun ftype ->
          match x with
          | Const c -> self#translate_lhs_const_expr c ftype
          | CastE (TPtr _, e) when exp_is_zero e -> zero_constant_expr
          | CastE (TInt _, CastE (TPtr _, e)) when exp_is_zero e -> zero_constant_expr
          | Lval lval -> self#translate_lhs_variable_expr lval ftype
          | SizeOf t -> size_of_type fdecls t
          | SizeOfE e -> size_of_exp_type fdecls e
          | SizeOfStr s ->
             let (_, _, len) = mk_constantstring s in int_constant_expr len
          | BinOp (op, x1, x2, ty) -> self#translate_lhs_binop_expr op x1 x2 ty
          | UnOp (op, x1,_) -> self#translate_lhs_unop_expr op x1
          | CastE (_, e) -> self#translate_lhs_expr e
          | AddrOf lval
	    | StartOf lval -> self#translate_lhs_address lval ftype
          | CnApp ("ntp", [Some (Const (CStr s))],_)
            | CnApp ("ntp", [Some (CastE (_,Const (CStr s)))], _) ->
             XConst (IntConst (mkNumerical (String.length s)))
          | _ ->
             begin
               log_diagnostics_result
                 ~tag:"translate_lhs_expr"
                 ~msg:env#get_functionname
                 __FILE__ __LINE__
                 ["x: " ^ (e2s x)];
               random_constant_expr
             end)
        ~error:(fun e ->
          begin
            log_error_result
              ~tag:"translate_lhs_expr"
              ~msg:env#get_functionname
              __FILE__ __LINE__
              ["x: " ^ (e2s x); String.concat ", " e];
            random_constant_expr
          end)
        (type_of_exp fdecls x)
    with
    | CCHFailure p | CHFailure p ->
       raise
         (CCHFailure
            (LBLOCK [
                 STR "Error in translating exp ";
                 exp_to_pretty x;
		 STR ": " ;
                 p]))

  method private translate_lhs_unop_expr op x =
    match op with
    | Neg -> XOp (XNeg, [self#translate_lhs_expr x])
    | BNot -> XOp (XBNot, [self#translate_lhs_expr x])
    | LNot -> XOp (XLNot, [self#translate_lhs_expr x])

  method private translate_lhs_address lval ftype:xpr_t =
    let vmgr = env#get_variable_manager in
    match lval with
    | (Var (_, vid), offset) when vid > 0 ->
       TR.tfold
         ~ok:(fun vinfo ->
           if vinfo.vglob then
             XVar (env#mk_global_address_value vinfo offset ftype)
           else
             XVar (env#mk_stack_address_value vinfo offset ftype))
         ~error:(fun err ->
           begin
             log_error_result
               ~tag:"translate_lhs_address"
               ~msg:env#get_functionname
               __FILE__ __LINE__
               ["lval: " ^ (p2s (lval_to_pretty lval));
                String.concat ", " err];
             random_constant_expr
           end)
         (env#get_varinfo vid)
    | (Var _, _) -> random_constant_expr
    | (Mem e, offset) ->
       let memxpr = self#translate_lhs_expr e in
       begin
         match memxpr with
         | XVar v when env#is_initial_value v || env#is_function_return_value v ->
            TR.tfold
            ~ok:(fun memtype ->
              let memref = vmgr#memrefmgr#mk_external_reference v memtype in
              XVar (env#mk_memory_address_value memref#index offset))
            ~error:(fun e ->
              begin
                log_error_result
                  ~tag:"translate_lhs_address"
                  ~msg:env#get_functionname
                  __FILE__ __LINE__
                  ["lval: " ^ (p2s (lval_to_pretty lval));
                   String.concat ", " e];
                random_constant_expr
              end)
            (get_pointer_expr_target_type fdecls e)
         | XVar v when env#is_memory_address v -> XVar v
         | _ ->
            begin
              log_diagnostics_result
                ~tag:"translate_lhs_address"
                ~msg:env#get_functionname
                __FILE__ __LINE__
                ["lval: " ^ (p2s (lval_to_pretty lval))];
              random_constant_expr
            end
       end

  method private translate_lhs_binop_expr op x1 x2 ty =
    (* let ty = fenv#get_type_unrolled ty in *)
    let result = match op with
      | PlusA ->
         XOp (XPlus,[self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | MinusA ->
         XOp (XMinus, [self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | Mult ->
         XOp (XMult,  [self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | Div ->
         XOp (XDiv,   [self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | PlusPI
        | IndexPI ->
	 (* let targetTyp = match ty with
	   | (TPtr (tty, _)) -> tty
	   | _ ->
              raise
                (CCHFailure
		   (LBLOCK [
                        STR "Application of PlusPI to non-pointer type: ";
			typ_to_pretty ty])) in *)
	 (* let elementSize = size_of_type fdecls targetTyp in *)
         (* let xoffset = XOp (XMult, [elementSize; self#translate_lhs_expr x2]) in *)
         let xoffset = self#translate_lhs_expr x2 in
	 XOp (XPlus, [self#translate_lhs_expr x1; xoffset])
      | MinusPP ->
	 begin
	   match TR.tmap fenv#get_type_unrolled (type_of_exp fdecls x1) with
	   | Ok (TPtr (elTy, _)) ->
	      let elementSize = size_of_type fdecls elTy in
              let xdiff =
                XOp (XMinus,
                     [self#translate_lhs_expr x1; self#translate_lhs_expr x2]) in
	      XOp (XDiv, [xdiff; elementSize])
           | Error e ->
              begin
                log_error_result
                  ~tag:"translate_lhs_binop_expr"
                  ~msg:env#get_functionname
                  __FILE__ __LINE__
                  ["x1: " ^ (e2s x1);
                   "x2: " ^ (e2s x2);
                   String.concat ", " e];
                random_constant_expr
              end
	   | Ok t ->
              raise
                (CCHFailure
		   (LBLOCK [
                        STR "Application of MinusPP to non-pointer type: ";
			typ_to_pretty t]))
	 end
      | MinusPI ->
	 (* let elementSize = size_of_type fdecls ty in *)
         (* let xoffset = XOp (XMult, [elementSize; self#translate_lhs_expr x2]) in *)
         let xoffset = self#translate_lhs_expr x2 in
	 XOp (XMinus, [self#translate_lhs_expr x1; xoffset])
      | Mod when Option.is_some (CCHIntegerSemantics.unsigned_ikind ty) ->
         (* XMod is the Euclidean remainder: equal to % for unsigned *)
         XOp (XMod, [self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | Mod -> random_constant_expr
      | Shiftlt ->
         XOp (XShiftlt, [self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | Shiftrt ->
         XOp (XShiftrt, [self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | BAnd ->
         XOp (XBAnd, [self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | BOr ->
         XOp (XBOr, [self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | BXor ->
         XOp (XBXor, [self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | LAnd ->
         XOp (XLAnd, [self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | LOr ->
         XOp (XLOr, [self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | Lt ->
         XOp (XLt, [self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | Gt ->
         XOp (XGt, [self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | Le ->
         XOp (XLe, [self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | Ge ->
         XOp (XGe, [self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | Ne ->
         XOp (XNe, [self#translate_lhs_expr x1; self#translate_lhs_expr x2])
      | Eq ->
         XOp (XEq, [self#translate_lhs_expr x1; self#translate_lhs_expr x2]) in
    simplify_xpr result

  (* --------------------------- rhs translation ---------------------------- *)

  method translate_exp_with_code
           (ctxt:program_context_int) (e:exp): c_cmd_t list * xpr_t =
    ([], self#translate_exp ctxt e)

  method translate_exp (ctxt:program_context_int) (e:exp): xpr_t =
    let _ = context <- ctxt in
    let result = self#translate_rhs_expr e in
    let _ =
      log_diagnostics_result
        ~msg:(self#dmsg ctxt)
        ~tag:"sym_pointersets:translate_exp"
        __FILE__ __LINE__
        ["exp: " ^ (p2s (exp_to_pretty e));
         "result: " ^ (x2s result)] in
    result

  method private translate_rhs_const_expr (c:constant) =
    match c with
    | CStr s -> sym_constant_expr (memregmgr#mk_string_region_sym s)
    | _ -> random_constant_expr             (* TBD, see ref *)

  method private translate_rhs_expr (x:exp):xpr_t =
    let null_sym = memregmgr#mk_null_sym (-1) in
    let null_constant_expr = XConst (SymSet [null_sym]) in
    let default () =
      (* an unknown pointer value may be null *)
      let s = memregmgr#mk_uninterpreted_sym (p2s (exp_to_pretty x)) in
      self#with_null_sym s in
    TR.tfold
      ~ok:(fun typ ->
        let xpr =
          if is_pointer_type typ then
            match x with
            | Const c -> self#translate_rhs_const_expr c
            | CastE (TPtr _, e) when exp_is_zero e -> null_constant_expr
            | CastE (TInt _, CastE (TPtr _, e)) when exp_is_zero e ->
               null_constant_expr
            | Lval lval -> self#translate_rhs_variable_expr lval
            | AddrOf (Var (vname, vid), _)
              | StartOf (Var (vname, vid),_) when vid > 0 ->
               TR.tfold
               ~ok:(fun vinfo ->
                 let progvar = env#mk_program_var vinfo NoOffset SYM_VAR_TYPE in
                 let progvar =
                   if env#is_memory_variable progvar then
                     let (memref, _) = env#get_memory_variable progvar in
                     match memref#get_base with
                     | CStackAddress v -> v
                     | CGlobalAddress v -> v
                     | CBaseVar (v, _) -> v
                     | _ ->
                        raise
                          (CCHFailure
                             (LBLOCK [
                                  STR "Unexpected memory base for variable: ";
                                  STR vname]))
                   else
                     progvar in
                 if vinfo.vglob then
                   let s = memregmgr#mk_global_region_sym progvar in
                   sym_constant_expr s
                 else
                   let s = memregmgr#mk_stack_region_sym progvar in
                   sym_constant_expr s)
               ~error:(fun err ->
                 begin
                   log_error_result
                     ~tag:"translate_rhs_expr"
                     ~msg:env#get_functionname
                     __FILE__ __LINE__
                     ["x: " ^ (e2s x); String.concat ", " err];
                     default ()
                 end)
               (env#get_varinfo vid)
            | BinOp (op, x1, x2, ty) -> self#translate_rhs_binop_expr op x1 x2 ty
            | CastE (_, e) -> self#translate_rhs_expr e
            | _ -> default ()
          else
            random_constant_expr in
        if (is_pointer_type typ) && is_random xpr then
          default ()
        else
          xpr)
      ~error:(fun e ->
        begin
          log_error_result
            ~tag:"translate_rhs_expr"
            ~msg:env#get_functionname
            __FILE__ __LINE__
            ["x: " ^ (e2s x); String.concat ", " e];
          random_constant_expr
        end)
      (TR.tmap fenv#get_type_unrolled (type_of_exp fdecls x))

  (* The region symbol s together with its null symbol: the value of a
     pointer that points into region s or is null, as for a pointer
     parameter at function entry (sym_pointersets_function_translator). *)
  method private with_null_sym (s: symbol_t): xpr_t =
    XConst (SymSet [s; memregmgr#mk_null_sym s#getSeqNumber])

  (* The regions a pointer with value [base + offset] may point to. The
     address of a variable or a string literal is not null; an address held
     by an externally controlled variable (e.g., the initial value of a
     pointer parameter) may be null unless it is known not to be, and an
     uninterpreted address may be null. *)
  method private base_region_syms (base: memory_base_t): xpr_t =
    let regionsym = memregmgr#mk_base_region_sym base in
    match base with
    | CNull _ | CStringLiteral _ | CStackAddress _ | CGlobalAddress _
      | CBaseVar (_, NotNull) -> sym_constant_expr regionsym
    | CBaseVar (_, CanBeNull) | CUninterpreted _ ->
       self#with_null_sym regionsym

  method private translate_rhs_variable_expr (lval:lval) =
    let lvar = self#translate_lhs_lval lval in
    if lvar#isTmp || not (env#has_constant_offset lvar) then
      (* no variable, or more than one location: unknown *)
      random_constant_expr
    else
      match orakel#get_external_value context (XVar lvar) with
      | Some vx ->
         begin
           match vx with
           | XVar v when env#is_memory_address v ->
              let memref = env#get_memory_reference v in
              self#base_region_syms memref#get_base
           | _ -> XVar lvar
         end
      | _ -> XVar lvar

  method private translate_rhs_binop_expr op x1 _x2 _ty =
    match op with
    | PlusPI | IndexPI | MinusPI -> self#translate_rhs_expr x1
    | _ -> random_constant_expr    (* TBD, see ref *)

  method private get_standard_condition _cond =
    None       (* TBD, see ref *)

  method translate_condition (_cfgcontext: program_context_int) (cond: exp) =
    let nullsyms = memregmgr#get_null_syms in
    let rec is_zero e = match e with
      | Const (CInt (i64, _, _)) -> (Int64.compare i64 Int64.zero) = 0
      | CastE (_, e) -> is_zero e
      | _ -> false in
    (* no single variable to constrain: a temporary, or a variable with a
       non-constant offset, which stands for more than one location *)
    let no_single_var (v: variable_t) =
      v#isTmp || not (env#has_constant_offset v) in
    let is_pointer_lval (lval: lval) =
      TR.tfold_default is_pointer_type false (type_of_lval fdecls lval) in
    (* p, (T) p as a condition: true iff p is not null (C11 6.8.4.1p2,
       6.5.9p6) *)
    let not_null_conds (lval: lval) =
      let symvar = self#translate_lhs_lval lval in
      if no_single_var symvar then
        (SKIP, SKIP)
      else
        (ASSERT (DISJOINT (symvar, nullsyms)),
         ASSERT (SUBSET (symvar, nullsyms))) in
    let swap (t, f) = (f, t) in
    match cond with
    | Lval lval | CastE (_, Lval lval) when is_pointer_lval lval ->
       not_null_conds lval
    | UnOp (LNot, CastE (_, Lval lval), _) when is_pointer_lval lval ->
       swap (not_null_conds lval)
    | BinOp (Ne, Lval lval, e, _) when is_zero e && is_pointer_lval lval ->
       not_null_conds lval
    | BinOp (Eq, Lval lval, e, _) when is_zero e && is_pointer_lval lval ->
       swap (not_null_conds lval)
    | UnOp (LNot, (Lval lval as e), _)
         when (TR.tfold_default is_pointer_type false (type_of_exp fdecls e)) ->
       let symvar = self#translate_lhs_lval lval in
       if no_single_var symvar then
         (SKIP, SKIP)
       else
         let tcond = ASSERT (SUBSET (symvar, nullsyms)) in
         let fcond = ASSERT (DISJOINT (symvar, nullsyms)) in
         (tcond, fcond)
    | BinOp (Ne, CastE(_, (Lval lval)), e, _) when is_zero e ->
       let symvar = self#translate_lhs_lval lval in
       if no_single_var symvar then
         (SKIP, SKIP)
       else
         let tcond = ASSERT (DISJOINT (symvar, nullsyms)) in
         let fcond = ASSERT (SUBSET (symvar, nullsyms)) in
         (tcond,fcond)
    | BinOp (Eq, CastE(_,(Lval lval)), e, _) when is_zero e ->
       let symvar = self#translate_lhs_lval lval in
       if no_single_var symvar then
         (SKIP, SKIP)
       else
         let tcond = ASSERT (SUBSET (symvar, nullsyms)) in
         let fcond = ASSERT (DISJOINT (symvar, nullsyms)) in
         (tcond, fcond)
    |_ ->
      (SKIP, SKIP)

end


(* only used to translate the lhs of an assignment *)
class sym_exp_translator_t (env:c_environment_int) orakel:exp_translator_int =
object (self)

  val mutable context = mk_program_context ()
  val fdecls = env#get_fdecls

  method translate_exp_with_code
           (ctxt:program_context_int) (e:exp): c_cmd_t list * xpr_t =
    ([], self#translate_exp ctxt e)

  method translate_exp (ctxt:program_context_int) (e:exp) =
    begin context <- ctxt; self#translate_expr e end

  method translate_lhs (ctxt:program_context_int) (lval:lval) =
    begin context <- ctxt; self#translate_lval lval end

  method private translate_const_expr (c:constant):xpr_t =
    let logmsg () = () in
    match c with
    | CInt (i64, ik, _) ->
       num_constant_expr (mkNumerical_big (CCHBasicUtil.cint_to_big i64 ik))
    | CChr c -> num_constant_expr (mkNumerical_big (char_const_to_big c))
    | _ ->
       begin
         logmsg ();
         random_constant_expr
       end

  method private translate_expr (x:exp):xpr_t =
    TR.tfold
      ~ok:(fun ftype ->
        match x with
        | Const c -> self#translate_const_expr c
        | CastE (_, xx) ->
           (* An integer conversion that may change the value (C11
              6.3.1.3p2-3; issue 21) is applied to a constant operand and
              makes any other operand unknown. Previously every cast was
              the identity: (uint8_t)x > 100 with x == 300 folded to TRUE
              and made the else branch unreachable (issue 25). *)
           let inner = self#translate_expr xx in
           (match CCHIntegerSemantics.get_correction env context x with
            | None -> inner
            | Some c ->
               match inner with
               | XConst (IntConst n) ->
                  num_constant_expr (CCHIntegerSemantics.fold_constant c n)
               | _ -> random_constant_expr)
        | Lval lval -> self#translate_variable_expr lval ftype
        | AddrOf lval
          | StartOf lval -> self#translate_address lval ftype
        | BinOp (op, x1, x2, ty) -> self#translate_binop_expr op x1 x2 ty
        | _ ->
           begin
             log_diagnostics_result
               ~tag:"translate_expr"
               ~msg:env#get_functionname
               __FILE__ __LINE__
               ["x: " ^ (e2s x)];
             random_constant_expr
           end)
      ~error:(fun e ->
        begin
          log_error_result
            ~tag:"translate_expr"
            ~msg:env#get_functionname
            __FILE__ __LINE__
            ["x: " ^ (e2s x); String.concat ", " e];
          random_constant_expr
        end)
      (type_of_exp fdecls x)

  method private translate_address (lval: lval) (ftype: typ):xpr_t =
    let vmgr = env#get_variable_manager in
    match lval with
    | (Var (_, vid), offset) ->
       TR.tfold
         ~ok:(fun vinfo ->
           if vinfo.vglob then
             XVar (env#mk_global_address_value vinfo offset ftype)
           else
             XVar (env#mk_stack_address_value vinfo offset ftype))
         ~error:(fun err ->
           begin
             log_error_result
               ~tag:"translate_address"
               ~msg:env#get_functionname
               __FILE__ __LINE__
               ["lval: " ^ (p2s (lval_to_pretty lval));
                String.concat ", " err];
             random_constant_expr
           end)
         (env#get_varinfo vid)
    | (Mem e, offset) ->
       let memxpr = self#translate_expr e in
       begin
         match memxpr with
         | XVar v when env#is_initial_value v || env#is_function_return_value v ->
            TR.tfold
              ~ok:(fun memtype ->
                let memref = vmgr#memrefmgr#mk_external_reference v memtype in
                XVar (env#mk_memory_address_value memref#index offset))
              ~error:(fun err ->
                begin
                  log_error_result
                    ~tag:"translate_address"
                    ~msg:env#get_functionname
                    __FILE__ __LINE__
                    ["e: " ^ (e2s e);
                     "memxpr: " ^ (x2s memxpr);
                     "v: " ^ (p2s v#toPretty);
                     String.concat ", " err];
                  random_constant_expr
                end)
              (get_pointer_expr_target_type fdecls e)
         | XVar v when env#is_memory_address v -> XVar v
         | _ ->
            begin
              log_diagnostics_result
                ~tag:"translate_address"
                ~msg:env#get_functionname
                __FILE__ __LINE__
                ["memxpr: " ^ (x2s memxpr)];
              random_constant_expr
            end
       end

  method private translate_binop_expr op x1 x2 _ty =
    let result = match op with
      | Lt -> XOp (XLt, [self#translate_expr x1; self#translate_expr x2])
      | Gt -> XOp (XGt, [self#translate_expr x1; self#translate_expr x2])
      | Le -> XOp (XLe, [self#translate_expr x1; self#translate_expr x2])
      | Ge -> XOp (XGe, [self#translate_expr x1; self#translate_expr x2])
      | Ne -> XOp (XNe, [self#translate_expr x1; self#translate_expr x2])
      | Eq -> XOp (XEq, [self#translate_expr x1; self#translate_expr x2])
      | PlusPI | IndexPI ->
         let offsetx = self#translate_expr x2 in
         XOp (XPlus, [self#translate_expr x1; offsetx])
      | _ -> random_constant_expr in
    simplify_xpr result

  method private translate_variable_expr (lval:lval) (_typ:typ):xpr_t =
    let lvar = self#translate_lval lval in
    if lvar#isTmp then
      (* An lval that is not represented by a variable has an unknown value.
         Conditions are translated outside a transaction, so env#mk_temp
         hands out the same temporary for every such lval: two unrelated
         values (e.g., p->cnt and p->max for an untracked p) would become
         syntactically equal and p->cnt >= p->max would simplify to TRUE,
         making the else branch unreachable. *)
      random_constant_expr
    else if env#has_constant_offset lvar then
      match orakel#get_external_value context (XVar lvar) with
      | Some vx ->
         let _ =
           log_diagnostics_result
             ~tag:"sym:translate_variable_expr"
             ~msg:env#get_functionname
             __FILE__ __LINE__
             ["lval: " ^ (p2s (lval_to_pretty lval));
              "lvar: " ^ (p2s lvar#toPretty);
              "vx: " ^ (x2s vx)] in
         vx
      | _ -> XVar lvar
    else
      (* non-constant offset: more than one location (issue #50) *)
      random_constant_expr

  method private externalize_offset offset =
    let default = CnApp ("variable-index", [], TInt (IInt, [])) in
    let externalize_exp e =
      match self#translate_expr e with
      | XConst (IntConst n) -> make_constant_exp n
      | _ -> default in
    match offset with
    | NoOffset -> NoOffset
    | Field (f, o) -> Field (f, self#externalize_offset o)
    | Index (e, o) -> Index (externalize_exp e, self#externalize_offset o)

  method private translate_lval lval =
    let rec is_constant_index offset result =
      result &&
        match offset with
        | NoOffset -> true
        | Field (_f, o) -> is_constant_index o result
        | Index (e, o) ->
           match e with CnApp _ -> false | _ -> is_constant_index o result in
    match lval with
    | (Var (_, vid), offset) ->
       TR.tfold
         ~ok:(fun vinfo ->
           let eoffset = self#externalize_offset offset in
           if is_constant_index eoffset true then
             let otype = type_of_offset env#get_fdecls vinfo.vtype offset in
             if vinfo.vaddrof && vinfo.vglob then
               env#mk_global_memory_variable vinfo eoffset otype SYM_VAR_TYPE
             else if vinfo.vaddrof then
               env#mk_stack_memory_variable vinfo eoffset otype SYM_VAR_TYPE
             else
               env#mk_program_var vinfo eoffset SYM_VAR_TYPE
           else
             env#mk_temp SYM_VAR_TYPE)
         ~error:(fun err ->
           begin
             log_error_result
               ~tag:"translate_lval"
               ~msg:env#get_functionname
               __FILE__ __LINE__
               ["lval: " ^ (p2s (lval_to_pretty lval));
                String.concat ", " err];
             env#mk_temp SYM_VAR_TYPE
           end)
         (env#get_varinfo vid)
    | (Mem e, offset) ->
       match self#translate_exp context e with
       | XVar v when env#is_memory_address v ->
          let (memref, moffset) = env#get_memory_address v in
          (match consistent_access_offset fdecls e memref moffset with
           | Some moffset ->
              let resultv =
                env#mk_memory_variable
                  memref#index (add_offset moffset offset) SYM_VAR_TYPE in
              let _ =
                log_diagnostics_result
                  ~tag:"sym:translate_lval"
                  ~msg:env#get_functionname
                  __FILE__ __LINE__
                  ["e: " ^ (p2s (exp_to_pretty e));
                   "v: " ^ (p2s v#toPretty);
                   "resultv: " ^ (p2s resultv#toPretty)] in
              resultv
           | None -> self#type_inconsistent_access lval)
       | XVar v when env#is_initial_value v || env#is_function_return_value v ->
          let resultv =
            (match type_of_exp fdecls e with
             | Ok (TPtr (t, _)) ->
                env#mk_base_address_memory_variable v offset t SYM_VAR_TYPE
             | Error err ->
                begin
                  log_error_result
                    ~tag:"translate_lval"
                    ~msg:env#get_functionname
                    __FILE__ __LINE__
                    ["lval: " ^ (p2s (lval_to_pretty lval));
                     "v: " ^ (p2s v#toPretty);
                     String.concat ", " err];
                  env#mk_temp SYM_VAR_TYPE
                end
             | _ ->
                env#mk_temp SYM_VAR_TYPE) in
          let _ =
            log_diagnostics_result
              ~tag:"translate_lval"
              ~msg:env#get_functionname
              __FILE__ __LINE__
              ["v: " ^ (p2s v#toPretty);
               "resultv: " ^ (p2s resultv#toPretty)] in
          resultv
       | XVar _ ->
          let _ =
            log_diagnostics_result
              ~tag:"translate_lval:Mem:Var"
              ~msg:env#get_functionname
              __FILE__ __LINE__
              ["lval: " ^ (p2s (lval_to_pretty lval))] in
          env#mk_temp SYM_VAR_TYPE
       | XOp (XPlus, [XVar base; XConst (IntConst n)])
            when (env#is_initial_value base || env#is_function_return_value base) ->
          let ioffset = CCHTypesUtil.mk_constant_index_offset n in
          let (resultv, t) =
            (match type_of_exp fdecls e with
             | Ok (TPtr (t, _)) ->
                (env#mk_base_address_memory_variable
                   base (add_offset ioffset offset) t SYM_VAR_TYPE, t)
             | Error err ->
                begin
                  log_error_result
                    ~tag:"translate_lval"
                    ~msg:env#get_functionname
                    __FILE__ __LINE__
                    [String.concat ", " err];
                  raise
                    (CCHFailure
                       (LBLOCK [STR "Unable to obtain type from expression"]))
                end
             | _ ->
                raise
                  (CCHFailure
                     (LBLOCK [STR "Unexpected type in dereference"]))) in
          let _ =
            log_diagnostics_result
              ~tag:"translate_lval:index"
              ~msg:env#get_functionname
              __FILE__ __LINE__
              ["base: " ^ (p2s base#toPretty);
               "ioff: " ^ n#toString;
               "typ: " ^ (p2s (typ_to_pretty t));
               "resultv: " ^ (p2s resultv#toPretty)] in
          resultv

       | XOp (XPlus, [XVar base; XConst (IntConst n)])
            when env#is_memory_address base ->
          let (memref, memoff) = env#get_memory_address base in
          (* as in the numerical translator: pointer arithmetic shifts the last
             index of the address, and the lval offset is kept *)
          let accessoff =
            match shift_last_index memoff n with
            | Some off -> consistent_access_offset fdecls e memref off
            | None -> None in
          (match accessoff with
           | Some shiftedoff ->
              let v =
                env#mk_memory_variable memref#index
                  (add_offset shiftedoff offset) SYM_VAR_TYPE in
              let _ =
                log_diagnostics_result
                  ~tag:"translate_lval"
                  ~msg:env#get_functionname
                  __FILE__ __LINE__
                  ["base: " ^ (p2s base#toPretty);
                   "ioff: " ^ n#toString;
                   "v: " ^ (p2s v#toPretty)] in
              v
           | None -> self#type_inconsistent_access lval)
       | mem_e ->
          let _ =
            log_diagnostics_result
              ~tag:"translate_lval:Mem"
              ~msg:env#get_functionname
              __FILE__ __LINE__
              ["lval: " ^ (p2s (lval_to_pretty lval));
               "e: " ^ (p2s (exp_to_pretty e));
               "mem_e: " ^ (x2s mem_e)] in
          env#mk_temp SYM_VAR_TYPE
(*          let memtype = get_pointer_expr_target_type fdecls e in
          let memref =
            env#get_variable_manager#memrefmgr#mk_external_reference v memtype in
          let resultv = env#mk_memory_variable memref#index offset SYM_VAR_TYPE in
          let _ =
            log_diagnostics_result
              ~tag:"sym:translate_lval"
              ~msg:env#get_functionname
              __FILE__ __LINE__
              ["e: " ^ (p2s (exp_to_pretty e));
               "v: " ^ (p2s v#toPretty);
               "resultv: " ^ (p2s v#toPretty)] in
          resultv
       | _ ->
          env#mk_temp SYM_VAR_TYPE *)

  method private type_inconsistent_access (lval: lval): variable_t =
    let _ =
      log_diagnostics_result
        ~tag:"sym:translate_lval:type-inconsistent access"
        ~msg:env#get_functionname
        __FILE__ __LINE__
        ["lval: " ^ (p2s (lval_to_pretty lval))] in
    env#mk_temp SYM_VAR_TYPE

  (* Resolution of conditional post-initialized symbols at a
     branch. A location v written by a call through an out-parameter
     postcondition that holds only in the success outcome holds the symbol
     P (with the call's return-value variable rv), until it is resolved.
     The condition is translated in terms of external values (the orakel,
     with the numerical invariants of the previous round), so that a
     condition on a copy of the return value (status = f(&x); if (status
     != 0) ...) is a condition on rv. If the condition of an arm implies
     the success outcome, P is replaced by the established symbol on that
     arm; if it implies the error outcome, by the state before the call
     (prior-state variable). The arms of the resolution partition the
     states (v's value contains P or not: SUBSET is a meet, DISJOINT a
     removal), so it is sound; after the join of the arms of the branch the
     established symbol no longer depends on rv. rv is assigned only by the
     call, and every execution of the call assigns P to v, so if P is in v,
     rv is the return value of the execution that assigned it. *)
  method private arm_constraints (x: xpr_t) =
    let module P = CCHPostInitializedSymbol in
    let to_int (n: numerical_t) = try Some n#toInt with _ -> None in
    let constraint_of op k =
      match op with
      | XEq -> Some (P.ArmRange (Some k, Some k))
      | XNe -> Some (P.ArmNotEqual k)
      | XLt -> Some (P.ArmRange (None, Some (k - 1)))
      | XLe -> Some (P.ArmRange (None, Some k))
      | XGt -> Some (P.ArmRange (Some (k + 1), None))
      | XGe -> Some (P.ArmRange (Some k, None))
      | _ -> None in
    let negate op =
      match op with
      | XEq -> XNe | XNe -> XEq | XLt -> XGe | XGe -> XLt
      | XLe -> XGt | XGt -> XLe | _ -> op in
    let mirror op =
      match op with
      | XLt -> XGt | XGt -> XLt | XLe -> XGe | XGe -> XLe | _ -> op in
    let pair v op k =
      match (constraint_of op k, constraint_of (negate op) k) with
      | (Some t, Some e) -> Some (v, t, e)
      | _ -> None in
    match x with
    | XOp ((XEq | XNe | XLt | XLe | XGt | XGe) as op,
           [XVar v; XConst (IntConst n)]) ->
       Option.bind (to_int n) (pair v op)
    | XOp ((XEq | XNe | XLt | XLe | XGt | XGe) as op,
           [XConst (IntConst n); XVar v]) ->
       Option.bind (to_int n) (pair v (mirror op))
    | XVar v -> pair v XNe 0
    | XOp (XLNot, [XVar v]) -> pair v XEq 0
    | _ -> None

  method private outparam_resolutions (x: xpr_t): cmd_t list * cmd_t list =
    let module P = CCHPostInitializedSymbol in
    match env#get_conditional_outparams with
    | [] -> ([], [])
    | entries ->
       match self#arm_constraints x with
       | None -> ([], [])
       | Some (rv, tc, ec) ->
          let resolve (a: P.arm_constraint_t) =
            List.filter_map (fun (v, sym, prior) ->
                match P.from_symbol sym with
                | Some p when p.P.pi_rv_index = rv#getName#getSeqNumber ->
                   let replace rhs =
                     Some (make_branch [
                               [ASSERT (SUBSET (v, [sym])); ASSIGN_SYM (v, rhs)];
                               [ASSERT (DISJOINT (v, [sym]))]]) in
                   (match P.arm_outcome p.P.pi_condition a with
                    | P.Success -> replace (SYM (P.to_symbol (P.established p)))
                    | P.Error -> replace (SYM_VAR prior)
                    | P.Undecided -> None)
                | _ -> None) entries in
          (resolve tc, resolve ec)

  method translate_condition (context: program_context_int) (c: exp) =
    let make_assume (x:xpr_t) =
      if is_zero x || is_false x then
        (ASSERT FALSE,ASSERT TRUE)
      else if is_one x || is_true x then
        (ASSERT TRUE,ASSERT FALSE)
      else
        (SKIP,SKIP) in
    let x = self#translate_exp context c in
    let (tcond, econd) = make_assume x in
    match self#outparam_resolutions x with
    | ([], []) -> (tcond, econd)
    | (tres, eres) ->
       let arm cond res =
         make_command (CCHEngineUtil.symbol "outparam-resolution") (cond :: res) in
       (arm tcond tres, arm econd eres)

end


let get_num_exp_translator env orakel =
  new num_exp_translator_t env orakel


let get_sym_exp_translator env orakel =
  new sym_exp_translator_t env orakel


let get_sym_pointersets_exp_translator env orakel =
  new sym_pointersets_exp_translator_t env orakel
