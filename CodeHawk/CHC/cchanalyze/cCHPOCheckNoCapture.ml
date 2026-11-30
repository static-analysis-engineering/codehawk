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
open CHLanguage
open CHNumerical

(* chutil *)
open CHPrettyUtil

(* xprlib *)
open XprTypes
open XprToPretty

(* cchlib *)
open CCHBasicTypes
open CCHCaptureAnalysis
open CCHExternalPredicate
open CCHLibTypes
open CCHTypesToPretty

(* cchpre *)
open CCHPreTypes

(* cchanalyze *)
open CCHAnalysisTypes


let x2p = xpr_formatter#pr_expr
let p2s = pretty_to_string
let x2s x = p2s (x2p x)
let e2s e = p2s (exp_to_pretty e)


(* the captures of the direct callee for its parameter [j] (see
   CCHCalleeCaptures): channels, predicate (dependency), postconditions *)
let callee_captures
      (poq: po_query_int)
      (callee: varinfo)
      (j: int): (capture_channels_t * xpredicate_t * xpredicate_t list) option =
  match CCHCalleeCaptures.callee_captures
          ~caller:poq#env#get_functionname callee.vname callee.vid j with
  | Some (c, pc, posts, _) -> Some (c, pc, posts)
  | None -> None


class no_capture_checker_t
        (poq: po_query_int)
        (param: varinfo)
        (e: exp)
        (kind: capture_sink_kind_t)
        (invs: invariant_int list) =
object (self)

  method private is_call_kind =
    match kind with
    | CSCallArgument _ | CSStoreResult _ -> true
    | _ -> false

  method private is_param_initial_value (v: variable_t) =
    poq#env#is_initial_parameter_value v
    && (let (vinfo, _) = poq#env#get_initial_parameter_vinfo v in
        vinfo.vid = param.vid)

  (* ----------------------------- safe ------------------------------------- *)

  (* the value [x] does not carry the provenance of the parameter *)
  method private xpr_not_derived (x: xpr_t): string option =
    match x with
    | XConst (IntConst n) when n#equal numerical_zero -> Some "null pointer"
    | XVar v when self#is_param_initial_value v -> None
    | XVar v when poq#env#is_initial_parameter_value v ->
       let (vinfo, _) = poq#env#get_initial_parameter_vinfo v in
       Some ("initial value of parameter " ^ vinfo.vname)
    | XVar v when poq#env#is_initial_global_value v ->
       let var = poq#env#get_initial_value_variable v in
       Some ("initial value of global variable " ^ var#getName#getBaseName)
    | XVar v when poq#env#is_memory_address v ->
       let memref = poq#env#get_memory_reference v in
       (match memref#get_base with
        | CGlobalAddress _ -> Some "address with a global base"
        | CStringLiteral _ -> Some "address of a string literal"
        | CStackAddress _ -> Some "address of a local variable"
        | CBaseVar (bv, _) ->
           (match self#xpr_not_derived (XVar bv) with
            | Some msg -> Some ("address based on " ^ msg)
            | None -> None)
        | _ -> None)
    | XOp ((XPlus | XMinus), [xbase; _]) -> self#xpr_not_derived xbase
    | _ -> None

  method private inv_implies_safe (inv: invariant_int) =
    match inv#expr with
    | Some x ->
       (match self#xpr_not_derived x with
        | Some msg ->
           Some (DLocal [inv#index],
                 "value " ^ (x2s x) ^ " does not carry the provenance of "
                 ^ param.vname ^ ": " ^ msg)
        | None -> None)
    | None -> None

  method private check_safe_invariants =
    match invs with
    | [] ->
       begin
         poq#set_diagnostic ("no invariants for " ^ (e2s e));
         false
       end
    | _ ->
       List.exists (fun inv ->
           match self#inv_implies_safe inv with
           | Some (deps, msg) ->
              begin
                poq#record_safe_result deps msg;
                true
              end
           | None -> false) invs

  (* the direct callee and the argument index, for a call kind *)
  method private call_target: (varinfo * int) option =
    let direct target j =
      match target with
      | Lval (Var (_, vid), NoOffset) ->
         (match poq#fenv#get_varinfo_by_vid vid with
          | Ok vinfo -> Some (vinfo, j)
          | Error _ -> None)
      | _ ->
         begin
           poq#set_diagnostic
             "indirect call: the captures of the target are not known";
           None
         end in
    match kind with
    | CSCallArgument (target, j) -> direct target j
    | CSStoreResult (_, target, j) -> direct target j
    | _ -> None

  method private returns_pointer (callee: varinfo) =
    match CCHFileEnvironment.file_environment#get_type_unrolled callee.vtype with
    | TFun (rt, _, _, _) ->
       (match CCHFileEnvironment.file_environment#get_type_unrolled rt with TPtr _ -> true | _ -> false)
    | _ -> false

  (* A call argument is not captured by a callee that declares or guarantees
     captures(j, none), or captures(j, ret) with a pointer return type: the
     result of the call is a derived value, tracked by the capture analysis
     of this function (copies, return and stored-result sinks). A stored
     result does not carry the provenance of the argument if the callee
     declares or guarantees captures(j, none). *)
  method private check_safe_callee =
    match self#call_target with
    | None -> false
    | Some (callee, j) ->
       match callee_captures poq callee j with
       | None ->
          begin
            poq#set_diagnostic
              ("no captures declared or guaranteed for argument "
               ^ (string_of_int j) ^ " of " ^ callee.vname);
            false
          end
       | Some (c, pc, _) ->
          let deps = DEnvC ([], [PostAssumption (callee.vid, pc)]) in
          let safe =
            match (kind, c) with
            | (CSCallArgument _, CapNone) -> true
            | (CSCallArgument _, CapReturn) -> self#returns_pointer callee
            | (CSStoreResult _, CapNone) -> true
            | _ -> false in
          if safe then
            begin
              poq#record_safe_result deps
                (callee.vname ^ " "
                 ^ (p2s (xpredicate_to_pretty pc))
                 ^ (match c with
                    | CapReturn ->
                       ": the result is tracked by the capture analysis"
                    | _ -> ""));
              true
            end
          else
            begin
              poq#set_diagnostic
                (callee.vname ^ " " ^ (p2s (xpredicate_to_pretty pc))
                 ^ (match (kind, c) with
                    | (CSCallArgument _, CapReturn) ->
                       ": returned as a non-pointer value (exposure)"
                    | (CSStoreResult _, CapReturn) ->
                       ": the stored result may carry the argument"
                    | _ -> ""));
              false
            end

  method check_safe =
    self#check_safe_invariants
    || (self#is_call_kind && self#check_safe_callee)

  (* ----------------------- violation -------------------------------------- *)

  (* the value [x] is the initial value of the parameter, possibly with an
     offset *)
  method private xpr_is_param (x: xpr_t) =
    match x with
    | XVar v when self#is_param_initial_value v -> true
    | XVar v when poq#env#is_memory_address v ->
       (match (poq#env#get_memory_reference v)#get_base with
        | CBaseVar (bv, _) -> self#xpr_is_param (XVar bv)
        | _ -> false)
    | XOp ((XPlus | XMinus), [xbase; _]) -> self#xpr_is_param xbase
    | _ -> false

  (* A stored result captures the argument if the callee declares
     captures(j, ret) and a postcondition relating the return value to the
     argument (e.g., memcpy: return == s1), and the argument is (based on) the
     initial value of the parameter. *)
  method private check_violation_stored_result =
    match (kind, self#call_target) with
    | (CSStoreResult _, Some (callee, j)) ->
       (match callee_captures poq callee j with
        | Some (CapReturn, pc, posts) ->
           (match List.filter (xpredicate_relates_return_to_arg j) posts with
            | post :: _ ->
               List.exists (fun inv ->
                   match inv#expr with
                   | Some x when self#xpr_is_param x ->
                      let deps =
                        DEnvC ([inv#index],
                               [PostAssumption (callee.vid, pc);
                                PostAssumption (callee.vid, post)]) in
                      begin
                        poq#record_violation_result deps
                          ("value " ^ (x2s x) ^ " is (based on) the initial value of "
                           ^ param.vname ^ ": the result of " ^ callee.vname
                           ^ " (" ^ (p2s (xpredicate_to_pretty post))
                           ^ ") is stored: captured by "
                           ^ (capture_sink_kind_to_string kind));
                        true
                      end
                   | _ -> false) invs
            | [] -> false)
        | _ -> false)
    | _ -> false

  method check_violation =
    if self#is_call_kind then
      self#check_violation_stored_result
    else
      List.exists (fun inv ->
          match inv#expr with
          | Some x when self#xpr_is_param x ->
             let msg =
               "value " ^ (x2s x) ^ " is (based on) the initial value of "
               ^ param.vname ^ ": "
               ^ (match kind with
                  | CSReturn -> "captured through the return value"
                  | _ -> "captured by "
                         ^ (capture_sink_kind_to_string kind)) in
             begin
               poq#record_violation_result (DLocal [inv#index]) msg;
               true
             end
          | _ -> false) invs

  (* ----------------------- delegation ------------------------------------- *)
  method check_delegation = false

end


let check_no_capture
      (poq: po_query_int)
      (param: varinfo)
      (e: exp)
      (kind: capture_sink_kind_t) =
  (* At an address-of sink (&v, v the parameter) the exposed value is the
     content of v at this point, not the address of v (which always has a
     stack base). v is address-taken, so its content is represented by the
     memory variable at the stack address of v; the facts of the local
     variable v are not updated by assignments to an address-taken v (they
     may still give the initial value), and are not used. *)
  let invs =
    match (kind, e) with
    | (CSAddressOfCopy _, (AddrOf (Var (_, vid), NoOffset)
                           | StartOf (Var (_, vid), NoOffset))) ->
       CHTraceResult.tfold_default
         (fun vinfo ->
           let _ = poq#set_vinfo_diagnostic_invariants vinfo in
           List.filter_map (fun (inv, offset) ->
               match (offset, inv#get_fact) with
               | (NoOffset, NonRelationalFact (v, _))
                    when poq#env#is_memory_variable v -> Some inv
               | _ -> None) (poq#get_vinfo_offset_values vinfo))
         []
         (poq#env#get_varinfo vid)
    | (CSAddressOfCopy _, _) -> []
    | _ -> poq#get_invariants 2 in
  let _ = poq#set_diagnostic_invariants 2 in
  let checker = new no_capture_checker_t poq param e kind invs in
  checker#check_safe || checker#check_violation || checker#check_delegation
