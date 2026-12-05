(* =============================================================================
   CodeHawk C Analyzer
   Author: Henny Sipma
   ------------------------------------------------------------------------------
   The MIT License (MIT)

   Copyright (c) 2005-2020 Kestrel Technology LLC
   Copyright (c) 2020-2024 Henny B. Sipma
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
open CHLanguage
open CHNumerical

(* chutil *)
open CHLogger
open CHPrettyUtil

(* xprlib *)
open Xprt
open XprTypes
open XprToPretty
open Xsimplify

(* cchlib *)
open CCHBasicTypes
open CCHLibTypes
open CCHTypesUtil
open CCHTypesToPretty

(* cchpre *)
open CCHMemoryBase
open CCHPreTypes
open CCHPOPredicate
open CCHProofObligation

(* cchanalyze *)
open CCHAnalysisTypes

module TR = CHTraceResult


let x2p = xpr_formatter#pr_expr
let p2s = pretty_to_string
let e2s x = p2s (exp_to_pretty x)
let x2s x = p2s (x2p x)

let cd = CCHDictionary.cdictionary

class ptr_upper_bound_checker_t
        ?(strict=false)
        (poq:po_query_int)
        (typ:typ)
        (op:binop)
        (e1:exp)
        (e2:exp)
        (invs1:invariant_int list)
        (invs2:invariant_int list) =
object (self)

  method private get_predicate (a1: exp) (a2: exp): po_predicate_t =
    if strict then
      PPtrUpperBoundDeref (typ, op, a1, a2)
    else
      PPtrUpperBound  (typ, op, a1, a2)

  method private memref_to_string (memref: memory_reference_int): string =
    "memory base: " ^ (p2s (memory_base_to_pretty memref#get_base))

  (* The byte offset that must not exceed the size of the buffer. For
     ptr-upper-bound (not dereferenced) this is the offset of the resulting
     pointer (one past the end is allowed, C11 6.5.6p8). For
     ptr-upper-bound-deref (strict) the accessed object of type typ occupies
     sizeof(typ) bytes starting at that offset, so its end must not exceed
     the size: offset + sizeof(typ) <= size. Checking offset < size only
     covers the first byte (char b[10]; ((int * ) b)[2] accesses bytes 8..11).
     Equivalent when offset and size are multiples of sizeof(typ). *)
  method private end_offset (totaloffset: xpr_t) (typesize: xpr_t): xpr_t =
    if strict then
      simplify_xpr (XOp (XPlus, [totaloffset; typesize]))
    else
      totaloffset

  method var_implies_unsigned_length_conflict (invindex: int) (v: variable_t) =
    let default () =
      if poq#env#is_function_return_value v then
        let (pcs, epcs) = poq#get_postconditions v in
        let callee = poq#env#get_callvar_callee v in
        let _ =
          poq#set_diagnostic_arg
            4 ("function return value from " ^ callee.vname) in
        List.fold_left (fun acc (pc, _) ->
            match acc with
            | Some _ -> acc
            | _ ->
               match pc with
               | XRelationalExpr
                 (Eq, ReturnValue, NumConstant n) when n#lt numerical_zero ->
                  let deps =
                    DEnvC ([invindex], [PostAssumption (callee.vid, pc)]) in
                  let msg =
                    "function return value from: "
                    ^ callee.vname
                    ^ " may be negative: "
                    ^ n#toString
                    ^ " (maybe an error condition), which may be cast to a large "
                    ^ "positive value" in
                  Some (deps, msg)
               | _ -> None) None (pcs @ epcs)
      else
        None in

    if poq#env#is_tainted_value v then
      match poq#env#get_tainted_value_bounds v with
      | (Some (XConst (IntConst n)), _)  when n#lt numerical_zero ->
         let (msg, callee, pc) = poq#get_tainted_value_origin v in
         let deps = DEnvC ([invindex], [PostAssumption (callee.vid, pc)]) in
         let msg =
           msg
           ^
             " choose -1"
           ^ " to create a large positive value when cast to unsigned" in
         Some (deps, msg)
      | _ -> default ()
    else
      default ()

  method private unsigned_length_conflict =
    match e2 with
    | CastE (t, _) when is_unsigned_integral_type t ->
       let _ =
         poq#set_diagnostic_arg
           4 ("value is cast to unsigned: " ^  (p2s (typ_to_pretty t))) in
       List.fold_left (fun acc inv2 ->
           match acc with
           | Some _ -> acc
           | _ ->
              (* A negative constant lower bound is an over-approximation that
                 need not be attained; it is a violation only if the value is
                 negative on every execution, i.e., if the upper bound is
                 negative (or if a witness exists). *)
              match (inv2#lower_bound_xpr, inv2#upper_bound_xpr) with
              | (_, Some (XConst (IntConst n))) when n#lt numerical_zero ->
                 let deps = DLocal ([inv2#index]) in
                 let msg =
                   "negative value (upper bound: "
                   ^ n#toString
                   ^ ") is cast to a large positive value when cast to: "
                   ^ (p2s (typ_to_pretty t)) in
                 Some (deps, msg)
              | (Some (XConst (IntConst n)), _) when n#lt numerical_zero ->
                 begin
                   poq#set_diagnostic_arg
                     2 ("value may be negative (lower bound: " ^ n#toString
                        ^ ") and then cast to a large positive value");
                   None
                 end
              | (Some (XVar v), _) ->
                 self#var_implies_unsigned_length_conflict inv2#index v
              | _ -> None) None invs2
    | _ -> None

  method private unsigned_length_safe =
    match e2 with
    | CastE (t, _) when is_unsigned_integral_type t ->
       let _ =
         poq#set_diagnostic_arg
           4 ("value is cast to unsigned: " ^ (p2s (typ_to_pretty t))) in
       List.fold_left (fun acc inv2 ->
           acc
           || match inv2#lower_bound_xpr with
              | Some (XConst (IntConst n)) -> n#geq numerical_zero
              | _ -> false) false invs2
    | _ -> true


  (* ----------------------------- safe ------------------------------------- *)

  method private null_terminated_string_implies_pluspi_safe =
    match (e1, e2) with
    | (StartOf (Var (_vname1, vid1), NoOffset),
       CnApp ("ntp", [Some (StartOf (Var (vname2, vid2), NoOffset))], _))
      | (CastE (_, StartOf (Var (_vname1, vid1), NoOffset)),
         CnApp ("ntp",
                [Some (CastE (_, StartOf (Var (vname2, vid2), NoOffset)))], _))
      | (AddrOf (Var (_vname1, vid1), NoOffset),
         CnApp ("ntp", [Some (AddrOf (Var (vname2, vid2), NoOffset))], _))
      | (CastE (_, AddrOf (Var (_vname1, vid1), NoOffset)),
         CnApp ("ntp",
                [Some (CastE (_, AddrOf (Var (vname2, vid2), NoOffset)))],_)) ->
       TR.tfold
         ~ok:(fun vinfo1 ->
           TR.tfold
             ~ok:(fun vinfo2 ->
               begin
                 match (vinfo1.vtype,
                        poq#get_ntp_value (StartOf (Var (vname2, vid2), NoOffset))) with
                 | (TArray (_, Some (Const (CInt (len64, _, _))), _),
                    Some (inv, ntplen)) ->
                    let arraylen = num_constant_expr (mkNumericalFromInt64 len64) in
                    let xconstraint = XOp (XLt, [num_constant_expr ntplen; arraylen]) in
                    let sconstraint = simplify_xpr xconstraint in
                    if is_true sconstraint then
                      let deps = DLocal [inv#index]  in
                      let msg =
                        "null terminator was set in array "
                        ^ vinfo2.vname
                        ^ " at offset "
                        ^ ntplen#toString
                        ^ " in array: "
                        ^ vinfo1.vname
                        ^ " with length: "
                        ^ (x2s arraylen) in
                      Some (deps, msg)
                    else
                      begin
                        poq#set_diagnostic
                          ("null terminator found in a rray "
                           ^ vinfo2.vname
                           ^ " at offset "
                           ^ ntplen#toString
                           ^ " which may violate bound: "
                           ^ (x2s arraylen)
                           ^ " of array: "
                           ^ vinfo1.vname);
                        None
                      end
                 | _ ->
                    begin
                      poq#set_key_diagnostic
                        "DomainRef:string:null-termination"
                        "ability to track null-terminator";
                      None
                    end
               end)
             ~error:(fun err ->
               begin
                 log_diagnostics_result
                   ~tag:"null_terminated_string_implies_pluspi_safe"
                   ~msg:poq#env#get_functionname
                   __FILE__ __LINE__
                   [String.concat ", " err];
                 None
               end)
             (poq#env#get_varinfo vid2))
         ~error:(fun err ->
           begin
             log_diagnostics_result
               ~tag:"null_terminated_string_implies_pluspi_safe"
               ~msg:poq#env#get_functionname
               __FILE__ __LINE__
               [String.concat ", " err];
             None
           end)
         (poq#env#get_varinfo vid1)

    | _ ->
       match e2 with
       | CnApp ("ntp", [Some (StartOf (Var (_vname2, _vid2), NoOffset))], _)
         | CnApp
             ("ntp",
              [Some (CastE (_, StartOf (Var (_vname2, _vid2), NoOffset)))], _)
         | CnApp
             ("ntp",
              [Some
                 (CastE (_, CastE (_, StartOf (Var (_vname2, _vid2), NoOffset))))],
              _)
         | CnApp ("ntp", [Some (AddrOf (Var (_vname2, _vid2), NoOffset))], _)
         | CnApp
             ("ntp",
              [Some (CastE (_, AddrOf (Var (_vname2, _vid2), NoOffset)))],_)
         | CnApp
             ("ntp",
              [Some
                 (CastE (_, CastE (_, AddrOf (Var (_vname2, _vid2), NoOffset))))],
              _) ->
          begin
            poq#set_key_diagnostic
              "DomainRef:string:null-termination"
              "ability to track null-terminator";
            None
          end
       | _ -> None

  method private buffer_implies_pluspi_safe
                   (bname:string)
                   (invindex:int)
                   (xsize:xpr_t)         (* byte size *)
                   (xoffset:xpr_t)       (* byte size *)
                   (xindexincr:xpr_t)    (* index size *) =
    let typesize = size_of_type poq#fenv typ in
    let (op,xop) = (Le, XLe) in
    let scompare =
      if strict then
        "plus typesize (end of the accessed element) is less than or equal to"
      else
        "is less than or equal to" in
    let xbyteincr = simplify_xpr (XOp (XMult, [xindexincr; typesize]))  in
    let totaloffset = simplify_xpr (XOp (XPlus, [xoffset; xbyteincr])) in
    let endoffset = self#end_offset totaloffset typesize in
    let xconstraint = XOp (xop, [endoffset; xsize]) in
    let (b,sconstraint) = simplify_expr xconstraint in
    (* the same constraint in difference form (offset - size) op 0, which
       the simplifier can decide for symbolic sizes, e.g., size n * 4 with
       offset (n - 1) * 4 (array parameter declared int a[static n]) *)
    let diffconstraint =
      XOp (xop, [XOp (XMinus, [endoffset; xsize]); zero_constant_expr]) in
    let sconstraint =
      if is_true sconstraint then
        sconstraint
      else
        let (_, sdiff) = simplify_expr diffconstraint in
        if is_true sdiff then sdiff else sconstraint in
    if is_true sconstraint then
      let msg =
        ("offset: "
         ^  (x2s xoffset)
         ^ " plus increment "
         ^ (x2s xindexincr)
         ^ " times typesize: "
         ^ (x2s typesize)
         ^ " " ^ scompare
         ^ " size: "
         ^ (x2s xsize)
         ^ " of buffer: "
         ^ bname) in
      Some (DLocal [], msg)
    else if poq#is_global_expression xindexincr then
      match (poq#x2global xsize, poq#x2global xoffset, poq#x2global typesize) with
      | (Some gsize, Some goffset, Some gtsize) ->
         let gindexincr = poq#get_global_expression xindexincr in
         let gbyteincr = BinOp (Mult, gindexincr, gtsize, TInt (IInt, [])) in
         let gtotaloffset =
           if is_zero xoffset then
             gbyteincr
           else
             BinOp (PlusA,  goffset, gbyteincr, TInt (IInt, [])) in
         let gtotaloffset =
           if strict then
             BinOp (PlusA, gtotaloffset, gtsize, TInt (IInt, []))
           else
             gtotaloffset in
         let gpred =
           PValueConstraint (BinOp (op, gtotaloffset, gsize, TInt (IBool, []))) in
         begin
           match poq#check_implied_by_assumptions gpred with
           | Some pred ->
              let gdeps = DEnvC ([invindex], [GlobalApiAssumption pred]) in
              let msg =
                "constraint "
                ^ (p2s (po_predicate_to_pretty gpred))
                ^ " implied by global assumption "
                ^ (p2s (po_predicate_to_pretty pred)) in
              Some (gdeps,msg)
           | _ ->
              let xpred_r = po_predicate_to_xpredicate poq#fenv gpred in
              begin
                TR.tfold
                  ~ok:poq#mk_global_request
                  ~error:(fun e ->
                    log_diagnostics_result
                      ~tag:"buffer_implies_pluspi_safe"
                      ~msg:poq#fname
                      __FILE__ __LINE__
                      ["Unable to convert predicate to xpredicate: "
                       ^ (p2s (po_predicate_to_pretty gpred));
                       String.concat "; " e])
                  xpred_r;
                None
              end
         end
      | _ ->
         begin
           poq#set_diagnostic
             ("global increment: "
              ^ (e2s (poq#get_global_expression xindexincr)));
           None
         end
    else
      let simplifies =
        if b then
          " (remaining constraint: " ^  (x2s sconstraint) ^ ")"
        else
          "" in
      begin
        poq#set_diagnostic
          ("unable to prove constraint: " ^ (x2s xconstraint) ^ simplifies);
        None
      end

  method private check_pluspi_safe_xpr2
                   (vname: string)
                   (xsize: xpr_t)
                   (xoffset: xpr_t)
                   (deps1: dependencies_t)
                   (inv2index: int)
                   (x2: xpr_t)  =
    match self#buffer_implies_pluspi_safe vname inv2index xsize xoffset x2 with
    | Some (deps,msg) ->
       let deps = join_dependencies deps1 deps in
       let msg = "buffer: " ^ vname ^ ";" ^ msg in
       Some (deps, msg)
    | _ ->
       begin
         poq#set_diagnostic_arg 4 (x2s x2);
         None
       end

  method private invs2_implies_pluspi_safe
                   (vname: string)
                   (xsize: xpr_t)
                   (xoffset: xpr_t)
                   (deps1: dependencies_t) =
    List.fold_left (fun acc inv2 ->
        match acc with
        | Some _ -> acc
        | _ ->
           match inv2#upper_bound_xpr with
           | Some xincr ->
              self#check_pluspi_safe_xpr2
                vname xsize xoffset deps1 inv2#index xincr
           | _ ->
              match inv2#upper_bound_xpr_alternatives with
              | Some [] -> None
              | Some (h::tl) ->
                 begin
                   match self#check_pluspi_safe_xpr2
                           vname xsize xoffset deps1 inv2#index h with
                   | Some r ->
                      List.fold_left (fun acc x ->
                          match acc with
                          | None -> None
                          | Some (deps,msg) ->
                             match self#check_pluspi_safe_xpr2
                                     vname xsize xoffset deps1 inv2#index x with
                             | Some (d, m) ->
                                let deps = join_dependencies deps d in
                                let msg = msg ^ "; " ^  m in
                                Some (deps, msg)
                             | _ -> None) (Some r) tl
                   | _ -> None
                 end
              | _ -> None) None invs2

  method private memref_implies_pluspi_safe
                   (invindex: int) (memref: memory_reference_int) =
    match memref#get_base with
    | CStringLiteral _ ->
       begin
         match e2 with
         | CnApp ("ntp", [Some x], _) when (cd#index_exp e1) = (cd#index_exp x) ->
            let deps = DLocal [invindex] in
            let msg = "null terminator of string is within bounds" in
            Some (deps, msg)
         | _ ->
            begin
              poq#set_diagnostic ("unusual bounds expression for string literal");
              None
            end
       end
    | _ -> None

  method private var1_implies_pluspi_safe (invindex: int) (v: variable_t) =
    if poq#env#is_memory_address v then
      let memref = poq#env#get_memory_reference v in
      let _ =
        poq#set_diagnostic_arg
          3 ("memory address: " ^  (self#memref_to_string memref)) in
      self#memref_implies_pluspi_safe invindex memref
    else
      None

  method private xpr1_implies_pluspi_safe (invindex: int) (x: xpr_t) =
    match x with
    | XVar v -> self#var1_implies_pluspi_safe invindex v
    | _ -> None

  method private check_pluspi_safe_invs1 =
    List.fold_left (fun acc inv1 ->
        acc ||
          match inv1#upper_bound_xpr with
          | Some x ->
             begin
               match self#xpr1_implies_pluspi_safe inv1#index x with
               | Some (deps,msg) ->
                  begin
                    poq#record_safe_result deps msg;
                    true
                  end
               | _ -> false
             end
          | _ -> false) false invs1

  method private xpr_implies_pluspi_safe
                   (_inv1index: int) (_inv2index: int) (_x1: xpr_t) (_x2: xpr_t) =
    None

  method private inv_implies_pluspi_safe
                   (inv1: invariant_int) (inv2: invariant_int) =
    match (inv1#upper_bound_xpr, inv2#upper_bound_xpr) with
    | (Some x1, Some x2) ->
       self#xpr_implies_pluspi_safe inv1#index inv2#index x1 x2
    | _ -> None

  method private check_pluspi_safe_invs =
    match (invs1,invs2) with
    | ([], _) | (_, []) -> false
    | _ ->
       List.fold_left (fun acc1 inv1 ->
           acc1 ||
             List.fold_left (fun acc2 inv2 ->
                 acc2 ||
                   match self#inv_implies_pluspi_safe inv1 inv2 with
                   | Some (deps, msg) ->
                      begin
                        poq#record_safe_result deps msg;
                        true
                      end
                   | _ -> false) acc1 invs2) false invs1

  method check_safe =
    match self#null_terminated_string_implies_pluspi_safe with
    | Some (deps,msg) ->
       begin
         poq#record_safe_result deps msg;
         true
       end
    | _ ->
       (self#unsigned_length_safe)
       && (match op with
           | PlusPI | IndexPI ->
              begin
                match poq#get_buffer_offset_size 3 typ e1 with
                | Some (vname,xsize,xoffset,deps1) ->
                   begin
                     match self#invs2_implies_pluspi_safe
                             vname xsize xoffset deps1 with
                     | Some (deps, msg) ->
                        begin
                          poq#record_safe_result deps msg;
                          true
                        end
                     | _ ->
                        (* the buffer size does not decide the constraint
                           (e.g., a symbolic size from an api assumption);
                           the invariants may *)
                        self#check_pluspi_safe_invs1
                        || self#check_pluspi_safe_invs
                   end
                | _ ->
                   self#check_pluspi_safe_invs1 || self#check_pluspi_safe_invs
              end
           | _ -> false)

  (* ----------------------- violation -------------------------------------- *)

  method private buffer_implies_pluspi_violation
                   (_invindex:int)
                   (xsize:xpr_t)          (* byte size *)
                   (xoffset:xpr_t)        (* byte size *)
                   (xindexincr:xpr_t) =   (* index size *)
    let typesize = size_of_type poq#fenv typ in
    let xbyteincr = simplify_xpr (XOp (XMult, [xindexincr; typesize])) in
    let totaloffset = simplify_xpr (XOp (XPlus, [xoffset; xbyteincr])) in
    let endoffset = self#end_offset totaloffset typesize in
    let vxconstraint = XOp (XGt, [endoffset; xsize]) in
    let vsconstraint = simplify_xpr vxconstraint in
    if is_true vsconstraint then
      let xconstraint = XOp (XLe, [endoffset; xsize]) in
      let msg =
        ("offset: "
         ^ (x2s xoffset)
         ^ " plus increment: "
         ^ (x2s xindexincr)
         ^ " times typesize: "
         ^ (x2s typesize)
         ^ (if strict then
              " plus typesize (end of the accessed element)"
            else
              "")
         ^ " violates safety constraint:  "
         ^ (x2s xconstraint)) in
      Some (DLocal [], msg)
    else
      None

  (* Universal violation: every value of the increment violates the upper
     bound, i.e., its lower bound does. Each lower-bound alternative is a
     valid lower bound, so one violating alternative suffices. An upper
     bound that violates the constraint only shows that some value in the
     over-approximation does; that is not a violation without a witness
     (see the existential checks). *)
  method private invs2_implies_pluspi_universal_violation
                   (xsize: xpr_t) (xoffset: xpr_t) =
    List.fold_left (fun acc inv2 ->
        match acc with
        | Some _ -> acc
        | _ ->
           let lbs =
             (match inv2#lower_bound_xpr with Some x -> [x] | _ -> [])
             @ (match inv2#lower_bound_xpr_alternatives with
                | Some l -> l
                | _ -> []) in
           List.fold_left (fun acc x ->
               match acc with
               | Some _ -> acc
               | _ ->
                  self#buffer_implies_pluspi_violation
                    inv2#index xsize xoffset x) None lbs) None invs2

  method private var2_implies_pluspi_existential_violation
                   (xsize: xpr_t)
                   (xoffset: xpr_t)
                   (inv2index: int)
                   (v: variable_t) =
    if poq#env#is_function_return_value v then
      let callee = poq#env#get_callvar_callee v in
      let (pcs,epcs) = poq#get_postconditions v in
      List.fold_left (fun acc (pc,_) ->
          match acc with
          | Some _ -> acc
          | _ ->
             match pc with
             | XTainted (ReturnValue,_,Some (NumConstant ub)) ->
                let xincr = num_constant_expr ub in
                begin
                  match self#buffer_implies_pluspi_violation
                          inv2index xsize xoffset xincr with
                  | Some (deps,msg) ->
                     let msg =
                       "return value from "
                       ^ callee.vname
                       ^ " may be tainted; choose value: "
                       ^ ub#toString
                       ^ " to violate the upper bound constraint; "
                       ^ msg in
                     Some (deps, msg)
                  | _ -> None
                end
             | _ -> None) None (pcs @ epcs)
    else if poq#env#is_tainted_value v then
      match poq#env#get_tainted_value_bounds v with
      | (_, Some ub) ->
         begin
           match self#buffer_implies_pluspi_violation
                   inv2index xsize xoffset ub with
           | Some (deps,msg) ->
              let (s, callee, pc) = poq#get_tainted_value_origin v in
              let d = DEnvC ([inv2index],[PostAssumption (callee.vid,pc)]) in
              let deps = join_dependencies deps d in
              let msg =
                msg
                ^ "; "
                ^ s
                ^ " choose value: "
                ^ (x2s ub)
                ^ " to violate the upper bound" in
              Some (deps, msg)
           | _ -> None
         end
      | _ -> None
    else
      None

  (* Existential violation: requires a witness, i.e., a value that can be
     chosen (tainted value, callee postcondition); a constant upper bound
     alone is not a witness. *)
  method private xpr2_implies_pluspi_existential_violation
                   (xsize: xpr_t) (xoffset: xpr_t) (inv2index: int) (x: xpr_t) =
    match x with
    | XVar v ->
       self#var2_implies_pluspi_existential_violation xsize xoffset inv2index v
    | _ -> None

  method private xpr2lst_implies_pluspi_existential_violation
                   (xsize: xpr_t)
                   (xoffset: xpr_t)
                   (inv2index: int)
                   (xlst: xpr_t list) =
    match xlst with
    | [] -> None
    | _ ->
       List.fold_left (fun acc x ->
           match acc with
           | Some _ -> acc
           | _ ->
              self#xpr2_implies_pluspi_existential_violation
                xsize xoffset inv2index x) None xlst

  method private invs2_implies_pluspi_existential_violation
                   (xsize: xpr_t) (xoffset: xpr_t) =
    List.fold_left (fun acc inv2 ->
        match acc with
        | Some _ -> acc
        | _ ->
           match inv2#upper_bound_xpr with
           | Some x ->
              begin
                match self#xpr2_implies_pluspi_existential_violation
                        xsize xoffset inv2#index x with
                | Some r -> Some r
                | _ ->
                   match inv2#upper_bound_xpr_alternatives with
                   | None -> None
                   | Some l ->
                      self#xpr2lst_implies_pluspi_existential_violation
                        xsize xoffset inv2#index l
              end
           | _  ->
              match inv2#upper_bound_xpr_alternatives with
              | Some l ->
                 self#xpr2lst_implies_pluspi_existential_violation
                   xsize xoffset inv2#index l
              |  _ -> None) None invs2

  method check_violation =
    match self#unsigned_length_conflict with
    | Some (deps, msg) ->
       begin
         poq#record_violation_result deps msg;
         true
       end
    | _->
       match poq#get_buffer_offset_size 3 typ e1 with
       | Some (_, _, _, deps1) when CCHPOCheckBuffer.size_is_lower_bound deps1 ->
          (* the size is a lower bound from an api assumption *)
          false
       | Some (vname,xsize,xoffset,deps1) ->
          begin
            match op with
            | PlusPI | IndexPI ->
               begin
                 match self#invs2_implies_pluspi_universal_violation
                         xsize xoffset with
                 | Some (deps, msg) ->
                    let deps = join_dependencies deps1 deps in
                    let msg = "buffer: " ^ vname ^ "; " ^ msg in
                    begin
                      poq#record_violation_result deps msg;
                      true
                    end
                 | _ ->
                    match self#invs2_implies_pluspi_existential_violation
                            xsize xoffset with
                    | Some (deps,msg) ->
                       let deps  = join_dependencies deps1 deps in
                       let msg = "buffer: " ^ vname ^ "; " ^ msg in
                       begin
                         poq#record_violation_result deps msg;
                         true
                       end
                    | _ -> false
               end
            | _ -> false
          end
       | _ -> false

  (* ----------------------- delegation ------------------------------------- *)

  (* A request ptr-upperbound(p, n) with constant n > PTRDIFF_MAX cannot be
     satisfied by any object (C11 6.5.6p9: object sizes are bounded by the
     range of ptrdiff_t). Such an n is typically the upper bound of the
     type range of an index, not an actual index value; delegating it would
     only produce a (false) violation at every call site. *)
  method private is_unsatisfiable_offset (x: xpr_t) =
    match x with
    | XConst (IntConst n) -> n#gt (get_safe_upperbound ILong)
    | _ -> false

  method private xpr_implies_delegation
                   (invindices: int list) (x1: xpr_t) (x2: xpr_t) =
    match (poq#x2api x1, poq#x2api x2) with
    | _ when self#is_unsatisfiable_offset x2 ->
       begin
         poq#set_diagnostic_arg
           2 ("offset bound " ^ (x2s x2) ^ " exceeds the maximum object size");
         None
       end
    | (Some a1, Some a2)
         when poq#is_api_expression x1 || poq#is_api_expression x2 ->
       let pred = self#get_predicate a1 a2 in
       let deps = DEnvC (invindices,[ApiAssumption pred]) in
       let msg =
         "condition "
         ^ (p2s (po_predicate_to_pretty pred))
         ^ " delegated to the api" in
       Some (deps, msg)
    | (Some _, _) ->
       begin
         poq#set_diagnostic_arg 3 ("api:" ^ (x2s x1));
         None
       end
    | (_, Some _) ->
       begin
         poq#set_diagnostic_arg 4 ("api:" ^ (x2s x2));
         None
       end
    | _ -> None

  method private var_const_implies_delegation
                   (invindices: int list) (v1: variable_t) n =
    if self#is_unsatisfiable_offset (num_constant_expr n) then
      None
    else if poq#is_api_expression (XVar v1) then
      let pred =
        self#get_predicate
          (poq#get_api_expression (XVar v1)) (make_constant_exp n) in
      let deps = DEnvC (invindices, [ApiAssumption pred]) in
      let msg =
        "condition "
        ^ (p2s (po_predicate_to_pretty pred))
        ^ " delegated to the api" in
      Some (deps,msg)
    else if poq#env#is_memory_address v1 then
      let (memref, _offset) = poq#env#get_memory_address v1 in
      match memref#get_base with
      | CBaseVar (basevar, _) ->
         self#var_const_implies_delegation invindices basevar n
      | _ -> None
    else
      None

  method private var_api_implies_delegation
                   (invindices: int list) (v1: variable_t) (a2: exp) =
    if poq#is_api_expression (XVar v1) then
      let pred = self#get_predicate (poq#get_api_expression (XVar v1)) a2 in
      let deps = DEnvC ( invindices, [ApiAssumption pred]) in
      let msg =
        "condition  "
        ^ (p2s (po_predicate_to_pretty pred))
        ^ " delegated to the api" in
      Some (deps, msg)
    else  if poq#env#is_memory_address v1 then
      let (memref, _offset) = poq#env#get_memory_address v1 in
      match memref#get_base with
      | CBaseVar (basevar, _) ->
         self#var_api_implies_delegation invindices basevar a2
      | _ -> None
    else
      None

  method private inv1_implies_delegation (inv: invariant_int) =
    let r = None in
    let r =
      match r with
      | Some _ -> r
      | _ ->
         match inv#expr with
         | Some (XVar v) when
                poq#env#is_mut_memory_address v || poq#env#is_ref_memory_address v ->
            begin
              (match poq#x2api (XVar v) with
               | Some a1 when poq#is_api_expression (XVar v) ->
                  (match e2 with
                   | CnApp ("ntp", [Some len], xx)
                     | CastE (_, CnApp ("ntp", [Some len], xx))
                        when (cd#index_exp e1) = (cd#index_exp len) ->
                      let a2 = CnApp ("ntp", [Some a1], xx) in
                      let pred = self#get_predicate a1 a2 in
                      let deps = DEnvC ([inv#index], [ApiAssumption pred]) in
                      let msg =
                        "exclusive reference " ^ (p2s v#toPretty)
                        ^ "; condition " ^ (p2s (po_predicate_to_pretty pred))
                        ^ " delegated to the api" in
                      Some (deps, msg)
                   | _ -> None)
               | _ ->
                  begin
                    poq#set_diagnostic ("exclusive reference: " ^ (p2s v#toPretty));
                    None
                  end)
            end
         | _ -> None in
    r

  method private inv_implies_delegation
                   (inv1: invariant_int) (inv2: invariant_int) =
    let r = None in
    let r =
      match r with
      | Some _ -> r
      | _ ->
         match (inv1#expr, inv2#upper_bound_xpr) with
         | (Some x1, Some x2) ->
            self#xpr_implies_delegation [inv1#index; inv2#index] x1 x2
         | _ -> None in
    let r =
      match r with
      | Some _ -> r
      | _ ->
         match (inv1#expr, inv2#upper_bound_xpr) with
         | (Some (XVar v1), Some (XConst (IntConst n))) ->
            self#var_const_implies_delegation [inv1#index; inv2#index] v1 n
         | _ -> None in
    let r =
      match  r with
      | Some _ -> r
      | _ ->
         match (inv1#expr, inv2#upper_bound_xpr) with
         | (Some (XVar v1), Some a2) when poq#is_api_expression  a2 ->
            self#var_api_implies_delegation
              [inv1#index; inv2#index] v1 (poq#get_api_expression a2)
         | _ -> None in
    r

  method private buffer_implies_pluspi_delegation
                   (bname:string)
                   (invindex:int)
                   (xsize:xpr_t)      (* byte size *)
                   (xoffset:xpr_t)    (* byte size *)
                   (xincr:xpr_t)      (* index size *)   =
    let typesize = size_of_type poq#fenv typ in
    let xbyteincr = simplify_xpr (XOp (XMult, [xincr; typesize])) in
    let totaloffset = simplify_xpr (XOp (XPlus, [xoffset; xbyteincr])) in
    let endoffset = self#end_offset totaloffset typesize in
    let xconstraint = XOp (XLe, [endoffset; xsize]) in
    let sconstraint = simplify_xpr xconstraint in
    if poq#is_api_expression sconstraint then
      let aconstraint = poq#get_api_expression sconstraint in
      let pred = PValueConstraint aconstraint in
      let deps = DEnvC ( [invindex],[ApiAssumption pred]) in
      let msg =
        "constraint (derived from buffer: "
        ^ bname
        ^ " with size: "
        ^  (x2s xsize)
        ^ " and offset: "
        ^ (x2s xoffset)
        ^ "): "
        ^ (p2s (po_predicate_to_pretty pred))
        ^ " delegated to the api" in
      Some (deps,msg)
    else
      None

  method private check_pluspi_delegation_xpr2
                   (vname: string)
                   (xsize: xpr_t)
                   (xoffset: xpr_t)
                   (deps1: dependencies_t)
                   (inv2index: int)
                   (x2: xpr_t)  =
    match self#buffer_implies_pluspi_delegation
            vname inv2index xsize xoffset x2 with
    | Some (deps, msg) ->
       let deps = join_dependencies deps1 deps in
       let msg = "buffer: " ^ vname ^ "; " ^ msg in
       Some (deps, msg)
    | _ ->
       None

  method private invs2_implies_pluspi_delegation
                   (vname: string)
                   (xsize: xpr_t)
                   (xoffset: xpr_t)
                   (deps1: dependencies_t) =
    List.fold_left (fun acc inv2 ->
        match acc with
        | Some _ -> acc
        | _ ->
           match inv2#upper_bound_xpr with
           | Some xincr ->
              self#check_pluspi_delegation_xpr2
                vname xsize xoffset deps1 inv2#index xincr
           | _ -> None) None invs2

  method check_delegation =
    match (invs1, invs2) with
    | ([], _) -> false
    | (_, []) ->
       List.fold_left (fun acc1 inv1 ->
           acc1 ||
             match self#inv1_implies_delegation inv1 with
             | Some (deps, msg) ->
                begin
                  poq#record_safe_result deps msg;
                  true
                end
             | _ -> false) false invs1
    | _ ->
       List.fold_left (fun acc1 inv1 ->
           acc1 ||
             List.fold_left (fun acc2 inv2 ->
                 acc2 ||
                   match self#inv_implies_delegation inv1 inv2 with
                   | Some (deps,msg) ->
                      begin
                        poq#record_safe_result deps msg;
                        true
                      end
                   | _ ->
                      match op with
                      | PlusPI | IndexPI ->
                         begin
                           match poq#get_buffer_offset_size 3 typ e1 with
                           | Some (vname,xsize,xoffset,deps1) ->
                              begin
                                match self#invs2_implies_pluspi_delegation
                                        vname xsize xoffset deps1 with
                                | Some (deps,msg) ->
                                   begin
                                     poq#record_safe_result deps msg;
                                     true
                                   end
                                | _ -> false
                              end
                           | _  -> false
                         end
                      | _ -> false) acc1 invs2) false invs1

end


let check_ptr_upper_bound
      ?(strict=false)
      (poq:po_query_int)
      (typ:typ)
      (op:binop)
      (e1:exp)
      (e2:exp) =
  let invs1 = poq#get_invariants 3 in
  let invs2 = poq#get_invariants 4 in
  let _ = poq#set_diagnostic_invariants 3 in
  let _ = poq#set_diagnostic_invariants 4 in
  let checker =
    new ptr_upper_bound_checker_t ~strict poq typ op e1 e2 invs1 invs2 in
  checker#check_safe || checker#check_violation || checker#check_delegation


(* The length is min(a, b) with b = ntp(e1) + 1, e.g., the number of bytes
   read by strncpy from its source (C11 7.24.2.4p2). The access is within
   bounds if e1 + a is within bounds, or if e1 is null-terminated within its
   object (then e1 + ntp(e1) + 1 is at most one past the end of the object).
   No violation is reported: that would require both alternatives to fail.
   If neither alternative can be proven the condition is delegated as a whole,
   with its min length, so that callers are not held to the stronger
   condition on a alone. *)
let check_ptr_upper_bound_min
      (poq: po_query_int)
      (typ: typ)
      (op: binop)
      (e1: exp)
      (a: exp)
      (b: exp) =
  let (ia, _) = ptr_upper_bound_min_indices in
  let invs1 = poq#get_invariants 3 in
  let invsa = poq#get_invariants ia in
  let _ = poq#set_diagnostic_invariants 3 in
  let _ = poq#set_diagnostic_invariants ia in
  let checker_a = new ptr_upper_bound_checker_t poq typ op e1 a invs1 invsa in
  let nt_alternative () =
    is_ntp_successor e1 b
    && CCHPOCheckNullTerminated.check_null_terminated_safe poq e1 invs1 in
  let delegation () =
    let a2s =
      List.fold_left (fun acc inv ->
          match inv#expr with
          | Some x ->
             (match poq#x2api x with
              | Some a2 -> (inv#index, x, a2) :: acc
              | _ -> acc)
          | _ -> acc) [] invsa in
    let a2s =
      match (a2s, a) with
      | ([], Const (CInt _)) -> [(-1, XConst (IntConst numerical_zero), a)]
      | _ -> a2s in
    List.exists (fun inv1 ->
        match inv1#expr with
        | Some x1 ->
           (match poq#x2api x1 with
            | Some a1 ->
               List.exists (fun (ia2, x2, a2) ->
                   if poq#is_api_expression x1 || poq#is_api_expression x2 then
                     let ntp1 =
                       BinOp
                         (PlusA,
                          CnApp ("ntp", [Some a1], TInt (IInt, [])),
                          Const (CInt (Int64.one, IInt, None)),
                          TInt (IInt, [])) in
                     let len = CnApp ("min", [Some a2; Some ntp1], TInt (IInt, [])) in
                     let pred = PPtrUpperBound (typ, op, a1, len) in
                     let invindices =
                       if ia2 < 0 then [inv1#index] else [inv1#index; ia2] in
                     let deps = DEnvC (invindices, [ApiAssumption pred]) in
                     let msg =
                       "condition "
                       ^ (p2s (po_predicate_to_pretty pred))
                       ^ " delegated to the api" in
                     begin
                       poq#record_safe_result deps msg;
                       true
                     end
                   else
                     false) a2s
            | _ -> false)
        | _ -> false) invs1 in
  checker_a#check_safe || nt_alternative () || delegation ()
