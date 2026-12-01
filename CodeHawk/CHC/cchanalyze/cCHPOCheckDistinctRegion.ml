(* =============================================================================
   CodeHawk C Analyzer
   Author: Henny Sipma
   ------------------------------------------------------------------------------
   The MIT License (MIT)

   Copyright (c) 2026 Aarno Labs LLC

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

(* xprlib *)
open XprTypes
open XprToPretty

(* cchlib *)
open CCHBasicTypes

(* cchpre *)
open CCHPreTypes

(* cchanalyze *)
open CCHAnalysisTypes


let x2s x = CHPrettyUtil.pretty_to_string (xpr_formatter#pr_expr x)


class distinct_region_checker_t
        (poq: po_query_int)
        (_e: exp)
        (region: int)
        (invs: invariant_int list) =
object (self)

  method private is_region_var (v: variable_t) =
    v#getName#getSeqNumber = region

  (* the value [x] is (based on) the region variable *)
  method private xpr_in_region (x: xpr_t) =
    match x with
    | XVar v when self#is_region_var v -> true
    | XVar v when poq#env#is_memory_address v ->
       (match (poq#env#get_memory_reference v)#get_base with
        | CBaseVar (bv, _) -> self#is_region_var bv
        | _ -> false)
    | XOp ((XPlus | XMinus), [xbase; _]) -> self#xpr_in_region xbase
    | _ -> false

  (* the value [x] cannot point into the region: null, or an address whose
     base is not the region variable and cannot be a heap region (global,
     string literal, stack) *)
  method private xpr_not_in_region (x: xpr_t): string option =
    match x with
    | XConst (IntConst n) when n#equal numerical_zero -> Some "null pointer"
    | XVar v when poq#env#is_memory_address v ->
       (match (poq#env#get_memory_reference v)#get_base with
        | CGlobalAddress _ -> Some "address with a global base"
        | CStringLiteral _ -> Some "address of a string literal"
        | CStackAddress _ -> Some "address of a local variable"
        | _ -> None)
    | XOp ((XPlus | XMinus), [xbase; _]) -> self#xpr_not_in_region xbase
    | _ -> None

  method check_safe =
    List.exists (fun (inv: invariant_int) ->
        match inv#expr with
        | Some x ->
           (match self#xpr_not_in_region x with
            | Some msg ->
               begin
                 poq#record_safe_result
                   (DLocal [inv#index])
                   ("value " ^ (x2s x) ^ " is not in region "
                    ^ (string_of_int region) ^ ": " ^ msg);
                 true
               end
            | None -> false)
        | None -> false) invs

  method check_violation =
    List.exists (fun (inv: invariant_int) ->
        match inv#expr with
        | Some x when self#xpr_in_region x ->
           begin
             poq#record_violation_result
               (DLocal [inv#index])
               ("value " ^ (x2s x) ^ " is (based on) the region variable "
                ^ (string_of_int region) ^ ": the regions are the same");
             true
           end
        | _ -> false) invs

  method check_delegation = false

end


let check_distinct_region (poq: po_query_int) (e: exp) (region: int) =
  let invs = poq#get_invariants 1 in
  let _ = poq#set_diagnostic_invariants 1 in
  let checker = new distinct_region_checker_t poq e region invs in
  checker#check_safe || checker#check_violation || checker#check_delegation
