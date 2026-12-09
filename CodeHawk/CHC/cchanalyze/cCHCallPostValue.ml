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

(* cchlib *)
open CCHBasicTypes
open CCHLibTypes
open CCHPreTypes

(* cchanalyze *)
open CCHAnalysisTypes

module P = CCHPostInitializedSymbol


type t = {
    cpv_callee: string;
    cpv_callee_vid: int;
    cpv_line: int;
    cpv_rv_index: int;
    cpv_condition: P.condition_t;
    cpv_op: binop;
    cpv_bound: numerical_t;
    cpv_post: xpredicate_t
  }


(* (function name, index of the call-post-value variable) -> fact; filled
   by the call translator, read by the proof-obligation checkers of the same
   function in the same run (translation precedes checking) *)
let table: (string * int, t) Hashtbl.t = Hashtbl.create 13


let register (fname: string) (pv: int) (cpv: t) =
  Hashtbl.replace table (fname, pv) cpv


let lookup (fname: string) (pv: int): t option =
  Hashtbl.find_opt table (fname, pv)


let upper_bound (cpv: t): numerical_t option =
  match cpv.cpv_op with
  | Lt -> Some (cpv.cpv_bound#sub numerical_one)
  | Le | Eq -> Some cpv.cpv_bound
  | _ -> None


let lower_bound (cpv: t): numerical_t option =
  match cpv.cpv_op with
  | Gt -> Some (cpv.cpv_bound#add numerical_one)
  | Ge | Eq -> Some cpv.cpv_bound
  | _ -> None


(* bounds of the function-return-value variable with index rvix (the same
   call) from the invariants at the proof obligation *)
let return_value_bounds (poq: po_query_int) (rvix: int) =
  let vmgr = poq#env#get_variable_manager in
  let canonical =
    try Some (vmgr#get_canonical_fnvar_index rvix) with _ -> None in
  match canonical with
  | None -> ([], None, None)
  | Some cix ->
     List.fold_left (fun (deps, lb, ub) (inv: invariant_int) ->
         match inv#get_fact with
         | NonRelationalFact (v, _)
              when poq#env#is_function_return_value v
                   && poq#get_canonical_fnvar_index v = cix ->
            let maxo a b =
              match (a, b) with
              | (Some x, Some y) -> Some (if x#gt y then x else y)
              | (Some _, None) -> a
              | _ -> b in
            let mino a b =
              match (a, b) with
              | (Some x, Some y) -> Some (if x#lt y then x else y)
              | (Some _, None) -> a
              | _ -> b in
            let lb' = maxo lb inv#lower_bound in
            let ub' = mino ub inv#upper_bound in
            if lb' = lb && ub' = ub then
              (deps, lb, ub)
            else
              (inv#index :: deps, lb', ub')
         | _ -> (deps, lb, ub))
       ([], None, None) poq#get_function_return_value_invariants


let condition_holds (poq: po_query_int) (cpv: t): int list option =
  match cpv.cpv_condition with
  | P.Always | P.Established -> Some []
  | P.InRange (lb, ub) ->
     let (deps, vlb, vub) = return_value_bounds poq cpv.cpv_rv_index in
     let lbok =
       match (lb, vlb) with
       | (None, _) -> true
       | (Some c, Some v) -> v#geq (mkNumerical c)
       | (Some _, None) -> false in
     let ubok =
       match (ub, vub) with
       | (None, _) -> true
       | (Some c, Some v) -> v#leq (mkNumerical c)
       | (Some _, None) -> false in
     if lbok && ubok then Some deps else None
  | P.NotEqual c ->
     let (deps, vlb, vub) = return_value_bounds poq cpv.cpv_rv_index in
     let c = mkNumerical c in
     let excluded =
       (match vub with Some v -> v#lt c | None -> false)
       || (match vlb with Some v -> v#gt c | None -> false) in
     if excluded then Some deps else None


let applicable (poq: po_query_int) (v: CHLanguage.variable_t)
    : (t * int list) option =
  if poq#env#is_function_sideeffect_value v then
    match lookup poq#fname v#getName#getSeqNumber with
    | Some cpv ->
       (match condition_holds poq cpv with
        | Some deps -> Some (cpv, deps)
        | None -> None)
    | None -> None
  else
    None


let to_string (cpv: t): string =
  cpv.cpv_callee ^ "@" ^ (string_of_int cpv.cpv_line) ^ ": "
  ^ (P.condition_to_string cpv.cpv_condition) ^ " => "
  ^ (CHPrettyUtil.pretty_to_string
       (CCHExternalPredicate.xpredicate_to_pretty cpv.cpv_post))
