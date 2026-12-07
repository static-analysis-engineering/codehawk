(* =============================================================================
   CodeHawk C Analyzer
   Author: Henny Sipma
   ------------------------------------------------------------------------------
   The MIT License (MIT)

   Copyright (c) 2005-2019 Kestrel Technology LLC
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
open CCHTypesToPretty

(* cchpre *)
open CCHPOPredicate
open CCHPreTypes

(* cchanalyze *)
open CCHAnalysisTypes

module TR = CHTraceResult


let x2p = xpr_formatter#pr_expr
let p2s = pretty_to_string
let x2s x = p2s (x2p x)
let e2s e = p2s (exp_to_pretty e)


class index_upper_bound_checker_t
        (poq:po_query_int)
        (e1:exp)
        (e2:exp)
        (invs1:invariant_int list)
        (invs2:invariant_int list) =
object (self)

  method private mk_predicate a1 a2 = PIndexUpperBound (a1,a2)

  method private mk_safe_constraint x1 x2 = XOp (XLt, [x1; x2])

  method private mk_violation_constraint x1 x2 = XOp (XGe, [x1; x2])

  (* ----------------------------- safe ------------------------------------- *)

  method private global_implies_safe
                   (inv1index: int) (inv2index: int) (g1: exp) (g2: exp) =
    let pred = self#mk_predicate g1 g2 in
    match poq#check_implied_by_assumptions  pred with
    | Some pred ->
       let deps = DEnvC ([inv1index; inv2index],[GlobalApiAssumption pred]) in
       let msg = "index upper bound implied by global assumption: "
                   ^ (p2s (po_predicate_to_pretty pred)) in
       Some (deps,msg)
    | _ ->
       let xpred_r = po_predicate_to_xpredicate poq#fenv pred in
       begin
         TR.tfold
           ~ok:poq#mk_global_request
           ~error:(fun e ->
             log_diagnostics_result
               ~tag:"global_implies_safe"
               ~msg:poq#fname
               __FILE__ __LINE__
               ["Unable to convert predicate to xpredicate: "
                ^ (p2s (po_predicate_to_pretty pred));
                String.concat "; " e])
           xpred_r;
         None
       end

  method private xpr_implies_safe inv1index inv2index x1 x2 =
    let xconstraint = XOp (XLt, [x1; x2]) in
    let sconstraint = simplify_xpr xconstraint in
    if is_true sconstraint then
      let deps = DLocal [inv1index; inv2index] in
      let msg = "index: " ^  (x2s x1) ^ " and bound: "  ^ (x2s x2)
                ^ " satisfy constraint: " ^  (x2s xconstraint) in
      Some (deps,msg)
    else
      match (poq#x2global x1, poq#x2global x2) with
      | (Some g1,Some g2)
           when poq#is_global_expression x1 || poq#is_global_expression x2 ->
         begin
           match self#global_implies_safe inv1index inv2index g1 g2 with
           | Some r -> Some r
           | _ ->
              begin
                poq#set_diagnostic ("remaining constraint: " ^ (x2s sconstraint));
                None
              end
         end
      | _ ->
         begin
           poq#set_diagnostic ("remaining constraint: " ^ (x2s sconstraint));
           None
         end

  (* the index is a call-post-value (CCHCallPostValue): a location bounded
     by a success-conditional out-parameter postcondition of a call, whose
     success condition is established by the invariants for the return
     value of that call *)
  method private call_post_value_implies_safe
                   (inv1: invariant_int) (inv2: invariant_int) =
    let pv =
      match inv1#get_fact with
      | NonRelationalFact (_, FSymbolicExpr (XVar v)) -> Some v
      | _ ->
         (match inv1#upper_bound_xpr with Some (XVar v) -> Some v | _ -> None) in
    match (pv, inv2#lower_bound_xpr) with
    | (Some v, Some x2) ->
       (match CCHCallPostValue.applicable poq v with
        | Some (cpv, rvdeps) ->
           (match CCHCallPostValue.upper_bound cpv with
            | Some ub ->
               let x1 = num_constant_expr ub in
               if is_true (simplify_xpr (XOp (XLt, [x1; x2]))) then
                 let deps =
                   DEnvC
                     (List.sort_uniq Stdlib.compare
                        (inv1#index :: inv2#index :: rvdeps),
                      [PostAssumption (cpv.CCHCallPostValue.cpv_callee_vid,
                                       cpv.CCHCallPostValue.cpv_post)]) in
                 let msg =
                   "index bounded by the postcondition of "
                   ^ (CCHCallPostValue.to_string cpv) ^ ": "
                   ^ (x2s x1) ^ " < " ^ (x2s x2) in
                 Some (deps, msg)
               else
                 None
            | None -> None)
        | None -> None)
    | _ -> None

  method private inv_implies_safe inv1 inv2 =
    let r =
      match (inv1#upper_bound_xpr, inv2#lower_bound_xpr) with
      | (Some x1, Some x2) -> self#xpr_implies_safe inv1#index inv2#index x1 x2
      | _ -> None in
    match r with
    | Some _ -> r
    | None -> self#call_post_value_implies_safe inv1 inv2

  method check_safe =
    match (invs1, invs2) with
    | ([], []) ->
       begin
         poq#set_diagnostic
           ("no invariants for " ^ (e2s e1) ^ " and " ^ (e2s e2));
         false
       end
    | ([], _) ->
       begin
         poq#set_diagnostic ("no invariants for expression " ^ (e2s e1));
         false
       end
    | (_, []) ->
       begin
         poq#set_diagnostic ("no invariants for bound " ^ (e2s e2));
         false
       end
    | _ ->
       List.fold_left (fun acc1 inv1 ->
           acc1 ||
             List.fold_left (fun acc2 inv2 ->
                 acc2 ||
                   match self#inv_implies_safe inv1 inv2 with
                   | Some (deps,msg) ->
                      begin
                        poq#record_safe_result deps msg;
                        true
                      end
                   | _ -> false) acc1 invs2) false invs1

  (* ----------------------- violation -------------------------------------- *)

  method private xpr_implies_universal_violation invindices x1 x2 =
    let xconstraint = XOp (XGe, [x1; x2]) in
    let sconstraint = simplify_xpr xconstraint in
    if is_true sconstraint then
      let safeconstraint = XOp (XLt, [x1; x2]) in
      let deps = DLocal invindices in
      let msg =
        "index: " ^ (x2s x1)  ^ " and bound: " ^ (x2s x2)
        ^ " violate safety constraint: " ^ (x2s safeconstraint) in
      Some (deps, msg)
    else
      None

  method private var1_implies_existential_violation invindices v1 x2 =
    if poq#env#is_tainted_value v1 then
      let safeconstraint = self#mk_safe_constraint (XVar v1) x2 in
      let vconstraint = self#mk_violation_constraint (XVar v1) x2 in
      match poq#get_witness vconstraint v1 with
      | Some violationvalue ->
         let (s, callee, pc) = poq#get_tainted_value_origin v1 in
         let deps = DEnvC ( invindices, [PostAssumption (callee.vid,pc)]) in
         let msg =
           s ^ " choose value: " ^ (x2s violationvalue)
           ^ " to violate safety constraint: " ^ (x2s safeconstraint) in
         Some (deps, msg)
      | _ -> None
    else
      None

  method private xpr1_implies_existential_violation invindices x1 x2 =
    match x1 with
    | XVar v -> self#var1_implies_existential_violation invindices v x2
    | XOp (XPlus, [XVar v; xincr]) ->
       let xincr = simplify_xpr (XOp (XPlus, [x2; xincr])) in
       self#var1_implies_existential_violation invindices v xincr
    | XOp (XMinus, [XVar v; xdecr]) ->
       let xincr = simplify_xpr (XOp (XMinus, [x2; xdecr])) in
       self#var1_implies_existential_violation invindices v xincr
    | _ -> None

  (* xl are upper-bound alternatives of the index: an upper bound that
     violates the constraint is not a violation by itself (it need not be
     attained, issue 22); a violation requires a witness. *)
  method private xprlist_implies_existential_violation invindices xl x2 =
    List.fold_left (fun acc x1 ->
        match acc with
        | Some _ -> acc
        | _ -> self#xpr1_implies_existential_violation invindices x1 x2) None xl

  method private inv_implies_violation inv1 inv2 =
    let invindices = [inv1#index; inv2#index] in
    match (inv1#lower_bound_xpr, inv2#upper_bound_xpr) with
    | (Some x1, Some x2) ->
       begin
         match self#xpr_implies_universal_violation invindices x1 x2 with
         | Some r -> Some r
         | _ ->
            match self#xpr1_implies_existential_violation invindices x1 x2 with
            | Some r -> Some r
            | _ ->
               match (inv1#upper_bound_xpr_alternatives, inv2#upper_bound_xpr) with
               | (Some [], _) -> None
               | (Some xl, Some x2) ->
                  self#xprlist_implies_existential_violation invindices xl x2
               | _ -> None
       end
    | _ ->
       match (inv1#upper_bound_xpr_alternatives, inv2#upper_bound_xpr) with
       | (Some [], _) -> None
       | (Some xl, Some x2) ->
          self#xprlist_implies_existential_violation invindices xl x2
       | _ -> None

  method check_violation =
    match (invs1,invs2) with
    | ([],_) | (_,[]) -> false
    | _  ->
       List.fold_left (fun acc1 inv1 ->
           acc1 ||
             List.fold_left (fun acc2 inv2 ->
                 acc2 ||
                   match self#inv_implies_violation inv1 inv2 with
                   | Some (deps,msg) ->
                      begin
                        poq#record_violation_result deps msg;
                        true
                      end
                   | _ -> false) acc1 invs2) false invs1

  (* ----------------------- delegation ------------------------------------- *)

  method private inv_implies_delegation inv1 inv2 =
    match (inv1#expr, inv2#expr) with
    | (Some x1, Some x2) ->
       begin
         match (poq#x2api x1, poq#x2api x2) with
         | (Some a1, Some a2)
              when poq#is_api_expression x1 || poq#is_api_expression x2 ->
            let pred = self#mk_predicate a1 a2 in
            let deps = DEnvC ([inv1#index; inv2#index], [ApiAssumption pred]) in
            let msg =
              "condition " ^ (p2s (po_predicate_to_pretty pred))
              ^ " delegated to the api" in
            Some (deps,msg)
         | _ -> None
       end
    | _ -> None

  method check_delegation =
    match (invs1, invs2) with
    | ([],_) | (_,[]) -> false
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
                   | _ -> false) acc1 invs2) false invs1
end


let check_index_upper_bound (poq:po_query_int) (e1:exp) (e2:exp) =
  let invs1 = poq#get_invariants 1 in
  let invs2 = poq#get_invariants 2 in
  let _ = poq#set_diagnostic_invariants 1 in
  let _ = poq#set_diagnostic_invariants 2 in
  let checker = new index_upper_bound_checker_t poq e1 e2 invs1 invs2 in
  checker#check_safe || checker#check_violation || checker#check_delegation
