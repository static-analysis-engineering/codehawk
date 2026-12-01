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

(* chutil *)
open CHPretty

(* cchlib *)
open CCHBasicTypes
open CCHTypesToPretty

module H = Hashtbl
module TR = CHTraceResult


type capture_seed_t =
  | CSeedParameter of int
  | CSeedAddress of int


type capture_sink_kind_t =
  | CSStore of lval
  | CSReturn
  | CSCallArgument of exp * int
  | CSIntegerConversion of typ
  | CSAddressOfCopy of int
  | CSAsmOperand
  | CSStoreResult of lval * exp * int


type capture_sink_t = {
    cs_kind: capture_sink_kind_t;
    cs_value: exp;
    cs_location: location
  }


class type capture_analysis_int =
  object
    method seed: capture_seed_t
    method copies: int list
    method is_copy: int -> bool
    method derived: exp -> bool
    method store_is_sink: lval -> bool
    method conversion_is_sink: typ -> exp -> bool
    method address_of_is_sink: lval -> bool
    method call_result_sink: lval -> exp -> exp list -> (int * exp) option
    method is_pointer_comparison: binop -> exp -> exp -> bool
    method sinks: capture_sink_t list
  end


let p2s = CHPrettyUtil.pretty_to_string


let capture_sink_kind_to_string (k: capture_sink_kind_t): string =
  match k with
  | CSStore lv -> "store into " ^ (p2s (lval_to_pretty lv))
  | CSReturn -> "return"
  | CSCallArgument (target, j) ->
     "argument " ^ (string_of_int j) ^ " of call to "
     ^ (p2s (exp_to_pretty target))
  | CSIntegerConversion t ->
     "conversion to " ^ (p2s (typ_to_pretty t))
  | CSAddressOfCopy vid -> "address of copy (vid: " ^ (string_of_int vid) ^ ")"
  | CSAsmOperand -> "inline assembly operand"
  | CSStoreResult (lv, target, j) ->
     "store into " ^ (p2s (lval_to_pretty lv)) ^ " of the result of call to "
     ^ (p2s (exp_to_pretty target)) ^ " (argument " ^ (string_of_int j) ^ ")"


let capture_sink_kind_tag (k: capture_sink_kind_t): string =
  match k with
  | CSStore _ -> "st"
  | CSReturn -> "ret"
  | CSCallArgument _ -> "arg"
  | CSIntegerConversion _ -> "cv"
  | CSAddressOfCopy _ -> "ao"
  | CSAsmOperand -> "asm"
  | CSStoreResult _ -> "sr"


let capture_sink_to_pretty (s: capture_sink_t): pretty_t =
  LBLOCK [
      STR "line ";
      INT s.cs_location.line;
      STR ": ";
      exp_to_pretty s.cs_value;
      STR ": ";
      STR (capture_sink_kind_to_string s.cs_kind)]


(* Variables whose address is taken (or that are decayed, for arrays)
   anywhere in the function, conservatively including unevaluated operands
   of sizeof and the output operands of inline assembly. The traversal is
   complete (all statement kinds, including labels, try-finally and
   try-except, and inline assembly), unlike CCHTypesTransformer.block_walker_t,
   which skips some of them. *)
class address_taken_collector_t =
object (self)
  inherit CCHTypesTransformer.exp_walker_t as super

  val vids = H.create 7

  method is_address_taken (vid: int) = H.mem vids vid

  method! walk_exp (e: exp) =
    begin
      (match e with
       | AddrOf (Var (_, vid), _) | StartOf (Var (_, vid), _) ->
          H.replace vids vid ()
       | _ -> ());
      super#walk_exp e
    end

  method private instr (i: instr) =
    match i with
    | Set (lv, e, _) ->
       begin
         self#walk_lval lv;
         self#walk_exp e
       end
    | Call (lvo, target, args, _) ->
       begin
         (match lvo with Some lv -> self#walk_lval lv | None -> ());
         self#walk_exp target;
         List.iter self#walk_exp args
       end
    | VarDecl _ -> ()
    | Asm (_, _, outputs, inputs, _, _) ->
       (* output operands are written through their address *)
       begin
         List.iter (fun (_, _, lv) ->
             begin
               (match lv with
                | (Var (_, vid), _) -> H.replace vids vid ()
                | _ -> ());
               self#walk_lval lv
             end) outputs;
         List.iter (fun (_, _, e) -> self#walk_exp e) inputs
       end

  method block (b: block) = List.iter self#stmt b.bstmts

  method private stmt (s: stmt) =
    begin
      List.iter (fun l ->
          match l with
          | Case (e, _) -> self#walk_exp e
          | CaseRange (e1, e2, _) ->
             begin
               self#walk_exp e1;
               self#walk_exp e2
             end
          | Label _ | Default _ -> ()) s.labels;
      match s.skind with
      | Instr l -> List.iter self#instr l
      | Return (Some e, _) | ComputedGoto (e, _) -> self#walk_exp e
      | Return (None, _) | Goto _ | Break _ | Continue _ -> ()
      | If (e, b1, b2, _) ->
         begin
           self#walk_exp e;
           self#block b1;
           self#block b2
         end
      | Switch (e, b, _, _) ->
         begin
           self#walk_exp e;
           self#block b
         end
      | Loop (b, _, _, _) | Block b -> self#block b
      | TryFinally (b1, b2, _) ->
         begin
           self#block b1;
           self#block b2
         end
      | TryExcept (b1, (il, e), b2, _) ->
         begin
           self#block b1;
           List.iter self#instr il;
           self#walk_exp e;
           self#block b2
         end
    end

end


class capture_analyzer_t
        ~(unroll: typ -> typ)
        ~(is_pointer_exp: exp -> bool)
        ~(trackable: int -> bool)
        ~(result_may_carry: exp -> int -> bool)
        (seed: capture_seed_t)
        (addrtaken: int -> bool) =
object (self)

  val copies = H.create 7
  val mutable changed = false
  val mutable recording = false
  val mutable sinks: capture_sink_t list = []

  initializer
    match seed with
    | CSeedParameter vid -> H.replace copies vid ()
    | CSeedAddress _ -> ()

  method seed = seed

  method copies =
    List.sort compare (H.fold (fun k _ acc -> k :: acc) copies [])

  method sinks = List.rev sinks

  method changed = changed

  method start_pass (record: bool) =
    begin
      changed <- false;
      recording <- record;
      sinks <- []
    end

  method is_copy (vid: int) = H.mem copies vid

  method private is_seed_address (vid: int) =
    match seed with
    | CSeedAddress x -> x = vid
    | CSeedParameter _ -> false

  method private add_sink (k: capture_sink_kind_t) (e: exp) (loc: location) =
    if recording then
      sinks <- {cs_kind = k; cs_value = e; cs_location = loc} :: sinks

  method private can_track (vid: int) =
    trackable vid && not (addrtaken vid)

  method private is_pointer_type (t: typ) =
    match unroll t with
    | TPtr _ -> true
    | _ -> false

  (* conversion to this type does not expose the address *)
  method private is_benign_conversion (t: typ) =
    match unroll t with
    | TVoid _ -> true
    | TInt (IBool, _) -> true
    | _ -> false

  (* true if the value of [e] may carry the provenance of the seed *)
  method derived (e: exp): bool =
    match e with
    | Lval (Var (_, vid), _) -> self#is_copy vid
    | Lval (Mem _, _) -> false
    | AddrOf (Var (_, vid), _) | StartOf (Var (_, vid), _) ->
       self#is_seed_address vid
    | AddrOf (Mem e1, _) | StartOf (Mem e1, _) -> self#derived e1
    | BinOp ((PlusPI | MinusPI | IndexPI), e1, _, _) -> self#derived e1
    | BinOp (_, e1, e2, t) ->
       (* other binary operators yield integers, unless the result type is a
          pointer type *)
       self#is_pointer_type t && (self#derived e1 || self#derived e2)
    | Question (_, e1, e2, _) -> self#derived e1 || self#derived e2
    | CastE (t, e1) -> self#is_pointer_type t && self#derived e1
    | FnApp (_, _, el) | CnApp (_, el, _) ->
       List.exists (fun o ->
           match o with Some e -> self#derived e | None -> false) el
    | Const _ | SizeOf _ | SizeOfE _ | SizeOfStr _ | AlignOf _ | AlignOfE _
      | UnOp _ | AddrOfLabel _ -> false

  (* ------------------------------------------------ classification ---- *)

  method store_is_sink (lv: lval) =
    match lv with
    | (Var (_, vid), NoOffset) -> not (self#can_track vid)
    | _ -> true

  method conversion_is_sink (t: typ) (e: exp) =
    self#derived e
    && not (self#is_pointer_type t)
    && not (self#is_benign_conversion t)

  method address_of_is_sink (lv: lval) =
    match lv with
    | (Var (_, vid), _) -> self#is_copy vid
    | _ -> false

  (* the first derived argument whose provenance the result may carry *)
  method private call_result_carrier (target: exp) (args: exp list) =
    let rec find j l =
      match l with
      | [] -> None
      | a :: tl ->
         if self#derived a && result_may_carry target j then
           Some (j, a)
         else
           find (j + 1) tl in
    find 1 args

  method call_result_sink (lv: lval) (target: exp) (args: exp list) =
    if self#store_is_sink lv then
      self#call_result_carrier target args
    else
      None

  (* CIL's form of a comparison of two pointers: both operands are
     converted to an integer type *)
  method is_pointer_comparison (op: binop) (e1: exp) (e2: exp) =
    let is_cmp =
      match op with
      | Lt | Gt | Le | Ge | Eq | Ne -> true
      | _ -> false in
    let is_ptr_to_int (e: exp) =
      match e with
      | CastE (t, x) ->
         (match unroll t with TInt _ -> true | _ -> false) && is_pointer_exp x
      | _ -> false in
    is_cmp && is_ptr_to_int e1 && is_ptr_to_int e2

  (* ------------------------------------------------ traversal --------- *)

  (* records the sinks inside [e] that are not determined by the context in
     which the value of [e] is used (conversions, address of a copy) *)
  method private scan_exp (loc: location) (e: exp) =
    match e with
    | Const _ | SizeOf _ | SizeOfStr _ | AlignOf _ | AddrOfLabel _ -> ()
    | SizeOfE _ | AlignOfE _ -> ()     (* unevaluated *)
    | Lval lv -> self#scan_lval loc lv
    | AddrOf lv | StartOf lv ->
       begin
         (match lv with
          | (Var (_, vid), _) when self#address_of_is_sink lv ->
             self#add_sink (CSAddressOfCopy vid) e loc
          | _ -> ());
         self#scan_lval loc lv
       end
    | UnOp (_, e1, _) -> self#scan_exp loc e1
    | BinOp (op, (CastE (_, x1) as c1), (CastE (_, x2) as c2), _)
         when self#is_pointer_comparison op c1 c2 ->
       (* the conversions are CIL's form of a pointer comparison, which does
          not expose the address (TS 6010); the operands are scanned *)
       begin
         self#scan_exp loc x1;
         self#scan_exp loc x2
       end
    | BinOp (_, e1, e2, _) ->
       begin
         self#scan_exp loc e1;
         self#scan_exp loc e2
       end
    | Question (e1, e2, e3, _) ->
       begin
         self#scan_exp loc e1;
         self#scan_exp loc e2;
         self#scan_exp loc e3
       end
    | CastE (t, e1) ->
       begin
         (if self#conversion_is_sink t e1 then
            self#add_sink (CSIntegerConversion t) e1 loc);
         self#scan_exp loc e1
       end
    | FnApp (_, e1, el) ->
       begin
         self#scan_exp loc e1;
         List.iter (fun o ->
             match o with Some e -> self#scan_exp loc e | None -> ()) el
       end
    | CnApp (_, el, _) ->
       List.iter (fun o ->
           match o with Some e -> self#scan_exp loc e | None -> ()) el

  method private scan_lval (loc: location) ((host, off): lval) =
    begin
      (match host with
       | Var _ -> ()
       | Mem e -> self#scan_exp loc e);    (* dereference base: not a sink *)
      self#scan_offset loc off
    end

  method private scan_offset (loc: location) (off: offset) =
    match off with
    | NoOffset -> ()
    | Field (_, o) -> self#scan_offset loc o
    | Index (e, o) ->
       begin
         self#scan_exp loc e;
         self#scan_offset loc o
       end

  (* a derived value is assigned to [lv], which is not a sink *)
  method private add_copy (lv: lval) =
    match lv with
    | (Var (_, vid), NoOffset) ->
       if not (self#is_copy vid) then
         begin
           H.replace copies vid ();
           changed <- true
         end
    | _ -> ()

  method private instr (i: instr) =
    match i with
    | Set (lv, e, loc) ->
       begin
         self#scan_lval loc lv;
         self#scan_exp loc e;
         if self#derived e then
           (if self#store_is_sink lv then
              self#add_sink (CSStore lv) e loc
            else
              self#add_copy lv)
       end
    | Call (lvo, target, args, loc) ->
       begin
         self#scan_exp loc target;
         List.iteri (fun i a ->
             begin
               self#scan_exp loc a;
               if self#derived a then
                 self#add_sink (CSCallArgument (target, i + 1)) a loc
             end) args;
         match lvo with
         | Some lv ->
            begin
              self#scan_lval loc lv;
              match self#call_result_carrier target args with
              | Some (j, a) ->
                 if self#store_is_sink lv then
                   self#add_sink (CSStoreResult (lv, target, j)) a loc
                 else
                   self#add_copy lv
              | None -> ()
            end
         | None -> ()
       end
    | VarDecl _ -> ()
    | Asm (_, _, outputs, inputs, _, loc) ->
       begin
         List.iter (fun (_, _, lv) -> self#scan_lval loc lv) outputs;
         List.iter (fun (_, _, e) ->
             begin
               self#scan_exp loc e;
               if self#derived e then self#add_sink CSAsmOperand e loc
             end) inputs
       end

  method block (b: block) = List.iter self#stmt b.bstmts

  method private stmt (s: stmt) =
    match s.skind with
    | Instr l -> List.iter self#instr l
    | Return (Some e, loc) ->
       begin
         self#scan_exp loc e;
         if self#derived e then self#add_sink CSReturn e loc
       end
    | Return (None, _) | Goto _ | Break _ | Continue _ -> ()
    | ComputedGoto (e, loc) -> self#scan_exp loc e
    | If (e, b1, b2, loc) ->
       begin
         self#scan_exp loc e;
         self#block b1;
         self#block b2
       end
    | Switch (e, b, _, loc) ->
       begin
         self#scan_exp loc e;
         self#block b
       end
    | Loop (b, _, _, _) | Block b -> self#block b
    | TryFinally (b1, b2, _) ->
       begin
         self#block b1;
         self#block b2
       end
    | TryExcept (b1, (il, e), b2, loc) ->
       begin
         self#block b1;
         List.iter self#instr il;
         self#scan_exp loc e;
         self#block b2
       end

end


let analyze_block_captures
      ~(unroll: typ -> typ)
      ?(is_pointer_exp = fun (_: exp) -> false)
      ~(trackable: int -> bool)
      ?(result_may_carry = fun (_: exp) (_: int) -> true)
      (seed: capture_seed_t)
      (body: block): capture_analysis_int =
  let collector = new address_taken_collector_t in
  let _ = collector#block body in
  let analyzer =
    new capture_analyzer_t
      ~unroll
      ~is_pointer_exp
      ~trackable
      ~result_may_carry
      seed
      collector#is_address_taken in
  (* the set of copies only grows, and is bounded by the variables of the
     function, so the iteration terminates *)
  let rec closure () =
    begin
      analyzer#start_pass false;
      analyzer#block body;
      if analyzer#changed then closure ()
    end in
  begin
    closure ();
    analyzer#start_pass true;
    analyzer#block body;
    (analyzer :> capture_analysis_int)
  end


let analyze_function_captures
      (fdec: fundec) (seed: capture_seed_t): capture_analysis_int =
  let fenv = CCHFileEnvironment.file_environment in
  let unroll (t: typ) = fenv#get_type_unrolled t in
  let decls = fdec.sdecls in
  let trackable (vid: int) =
    if decls#is_formal vid || decls#is_local vid then
      TR.tfold_default
        (fun vinfo ->
          (not vinfo.vglob)
          && (match vinfo.vstorage with Static -> false | _ -> true)
          && (match unroll vinfo.vtype with
              | TArray _ | TComp _ | TFun _ | TBuiltin_va_list _ -> false
              | _ -> true))
        false
        (decls#get_varinfo_by_vid vid)
    else
      false in
  let result_may_carry (target: exp) (_j: int) =
    TR.tfold_default
      (fun t ->
        let rettype t =
          match unroll t with
          | TFun (r, _, _, _) -> Some r
          | TPtr (t', _) ->
             (match unroll t' with
              | TFun (r, _, _, _) -> Some r
              | _ -> None)
          | _ -> None in
        match rettype t with
        | Some r ->
           (match unroll r with
            | TPtr _ -> true
            | _ -> false)
        | None -> true)
      true
      (CCHTypesUtil.type_of_exp decls target) in
  let is_pointer_exp (e: exp) =
    TR.tfold_default
      (fun t -> match unroll t with TPtr _ -> true | _ -> false)
      false
      (CCHTypesUtil.type_of_exp decls e) in
  analyze_block_captures
    ~unroll ~is_pointer_exp ~trackable ~result_may_carry seed fdec.sbody
