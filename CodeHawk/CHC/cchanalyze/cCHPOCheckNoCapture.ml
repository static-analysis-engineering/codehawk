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
open CCHTypesToPretty

(* cchpre *)
open CCHPreTypes

(* cchanalyze *)
open CCHAnalysisTypes


let x2p = xpr_formatter#pr_expr
let p2s = pretty_to_string
let x2s x = p2s (x2p x)
let e2s e = p2s (exp_to_pretty e)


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

  method check_safe =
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

  method check_violation =
    if self#is_call_kind then
      begin
        poq#set_diagnostic
          ("capture depends on the captures guarantee of the callee ("
           ^ (capture_sink_kind_to_string kind) ^ "), not yet used");
        false
      end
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
  let invs = poq#get_invariants 2 in
  let _ = poq#set_diagnostic_invariants 2 in
  let checker = new no_capture_checker_t poq param e kind invs in
  checker#check_safe || checker#check_violation || checker#check_delegation
