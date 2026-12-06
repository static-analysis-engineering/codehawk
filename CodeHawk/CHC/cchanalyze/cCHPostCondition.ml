(* =============================================================================
   CodeHawk C Analyzer
   Author: Henny Sipma
   ------------------------------------------------------------------------------
   The MIT License (MIT)

   Copyright (c) 2005-2019 Kestrel Technology LLC
   Copyright (c) 2020      Henny B. Sipma
   Copyright (c) 2021-2026 Aarno Labs LLC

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
open CHPretty

(* chutil *)
open CHLogger

(* cchlib *)
open CCHBasicTypes
open CCHLibTypes
open CCHUtilities

(* cchpre *)
open CCHInvariantFact
open CCHPreTypes
open CCHProofScaffolding

(* cchanalyze *)
open CCHAnalysisTypes

module TR = CHTraceResult

let p2s = CHPrettyUtil.pretty_to_string

let fenv = CCHFileEnvironment.file_environment


(* [param_deref_term env v]: if [v] is the initial value of a memory variable
   that is a scalar or (nested) struct field of the object pointed to by a
   pointer parameter at entry (p->f, p->f.g, *p), the term for that location:
   ArgAddressedValue (arg n, offset). Union members (overlapping, C11
   6.7.2.1p16) and array elements are not included. *)
let param_deref_term
      (env: c_environment_int) (v: CHLanguage.variable_t): s_term_t option =
  let rec convert (off: offset): s_offset_t option =
    match off with
    | NoOffset -> Some ArgNoOffset
    | Field ((fname, ckey), rest) when (fenv#get_comp ckey).cstruct ->
       Option.map (fun r -> ArgFieldOffset (fname, r)) (convert rest)
    | _ -> None in
  try
    if env#is_initial_parameter_deref_value v then
      let mv = env#get_initial_value_variable v in
      let (memref, offset) = env#get_memory_variable mv in
      match memref#get_base with
      | CBaseVar (bv, _) when env#is_initial_parameter_value bv ->
         let (vinfo, poffset) = env#get_initial_parameter_vinfo bv in
         let soffset =
           match offset with
           (* *p: NoOffset is represented by index 0 (mk_memory_variable) *)
           | Index (e, NoOffset) when CCHBasicUtil.exp_is_zero e ->
              Some ArgNoOffset
           | _ -> convert offset in
         (match (poffset, soffset) with
          | (NoOffset, Some soff) when vinfo.vparam > 0 ->
             Some (ArgAddressedValue
                     (ArgValue (ParFormal vinfo.vparam, ArgNoOffset), soff))
          | _ -> None)
      | _ -> None
    else
      None
  with
  | CCHFailure _ | Not_found | Invalid_argument _ -> None


let record_postconditions
      (fundec: fundec)
      (env:c_environment_int)
      (invio:invariant_io_int)  =
  let fname = fundec.svar.vname in
  let writefree = CCHSideEffect.is_write_free fundec in

  (* If one of the return contexts returns a recursive call to itself,
     this context is removed from the list and relationships between
     parameters and returnvalue are removed from all other contexts
     (as the original parameters are likely not the same as those passed
     to the recursive call
   *)
  try
    let (recursion, postconditions) =
      List.fold_left (fun (frecursion,results) ctxt ->
          let locinv = invio#get_location_invariant ctxt in
          (* the location whose initial value is v (p->f, g) has that value
             at this return: the function is write-free, or the invariants
             at the return say so. The invariants account for all writes
             that may change the location, including writes through
             pointers that may alias it and calls. *)
          let unchanged_at_return (v: CHLanguage.variable_t) =
            writefree
            || (try
                  let x = env#get_initial_value_variable v in
                  List.exists (fun (inv: invariant_int) ->
                      match inv#get_fact with
                      | NonRelationalFact (_, FSymbolicExpr (XVar w)) ->
                         w#getName#getSeqNumber = v#getName#getSeqNumber
                      | _ -> false) (locinv#get_var_invariants x)
                with
                | CCHFailure p ->
                   begin
                     log_diagnostics_result
                       ~tag:"record_postconditions:unchanged_at_return"
                       ~msg:fname
                       __FILE__ __LINE__
                       [p2s p];
                     false
                   end) in
          let rv = env#get_return_var in
          let rinvs = locinv#get_var_invariants rv in
          let (recursion,facts) =
            List.fold_left (fun (recursion, acc) (rinv:invariant_int) ->
                if recursion then
                  (recursion,acc)
                else
                  try
                    match rinv#get_fact with
                    | NonRelationalFact (_,FSymbolicExpr (XVar v))
                         when env#is_initial_parameter_value v ->
                       let e = env#get_parameter_exp v in
                       begin
                         match e with
                         | Lval (Var (_vname, vid),NoOffset) ->
                            TR.tfold
                              ~ok:(fun vinfo ->
                                let param =
                                  ArgValue (ParFormal vinfo.vparam,ArgNoOffset) in
                                (false,
                                 (XRelationalExpr (Eq, ReturnValue, param)) :: acc))
                              ~error:(fun err ->
                                begin
                                  log_diagnostics_result
                                    ~tag:"record_postcondition"
                                    ~msg:env#get_functionname
                                    __FILE__ __LINE__
                                    [String.concat ", " err];
                                  (false, acc)
                                end)
                              (env#get_varinfo vid)
                         | _ -> (false, acc)
                       end
                    (* return == p->f: the value of p->f at entry; it is
                       also the value at return (a postcondition) if p->f
                       is unchanged at the return *)
                    | NonRelationalFact (_, FSymbolicExpr (XVar v))
                         when env#is_initial_parameter_deref_value v
                              && unchanged_at_return v ->
                       begin
                         match param_deref_term env v with
                         | Some t ->
                            (false, (XRelationalExpr (Eq, ReturnValue, t)) :: acc)
                         | _ -> (false, acc)
                       end
                    (* return == g: as for p->f *)
                    | NonRelationalFact (_, FSymbolicExpr (XVar v))
                         when env#is_initial_global_value v
                              && unchanged_at_return v ->
                       let e = env#get_global_exp v in
                       begin
                         match e with
                         | Lval (Var (vname, _vid), NoOffset) ->
                            let param = ArgValue (ParGlobal vname, ArgNoOffset) in
                            (false,
                             (XRelationalExpr (Eq, ReturnValue, param)) :: acc)
                         | _ -> (false, acc)
                       end
                    | NonRelationalFact (_, FSymbolicExpr (XVar v))
                         when env#is_function_return_value v &&
                                (let callee = env#get_callvar_callee v in
                                 callee.vname = env#get_functionname) ->
                       (true, [])
                    | NonRelationalFact (_, FIntervalValue (Some lb, Some ub))
                         when lb#equal ub ->
                       (false,
                        (XRelationalExpr (Eq, ReturnValue, NumConstant lb)) :: acc)
                    | NonRelationalFact (_,FIntervalValue (Some lb, Some ub)) ->
                       (false,
                        (XRelationalExpr (Ge, ReturnValue, NumConstant lb))
                        :: (XRelationalExpr (Le, ReturnValue, NumConstant ub))
                        :: acc)
                    | NonRelationalFact (_, FIntervalValue (Some lb, _)) ->
                       (false,
                        (XRelationalExpr (Ge, ReturnValue, NumConstant lb)) :: acc)
                    | NonRelationalFact (_, FIntervalValue (_, Some ub)) ->
                       (false,
                        (XRelationalExpr (Le, ReturnValue, NumConstant ub)) :: acc)
                    | _ -> (false, acc)
                  with
                  | CCHFailure e ->
                    begin
                      ch_error_log#add
                        "error in postcondition"
                        (LBLOCK [
                             STR fname;
                             STR ": ";
                             non_relational_fact_to_pretty rinv#get_fact;
                             STR ": ";
                             e]);
                      (false, acc)
                    end
                  | _ ->
                     begin
                       ch_error_log#add
                         "other error in postcondition"
                         (LBLOCK [
                              STR fname;
                              STR ": ";
                              non_relational_fact_to_pretty rinv#get_fact]);
                       (false, acc)
                     end) (false, []) rinvs in
          (frecursion || recursion,
           if recursion then
             results
           else
             facts :: results))
        (false, []) env#get_return_contexts in
    let postconditions =
      if recursion then
        List.map (fun r ->
            List.filter (fun p ->
                match p with
                | XRelationalExpr(_, ArgValue _,_)
                  | XRelationalExpr(_, _, ArgValue _)
                  | XRelationalExpr(_, ArgAddressedValue _, _)
                  | XRelationalExpr(_, _, ArgAddressedValue _) -> false
                | _ -> true) r) postconditions
      else
        postconditions in
    match postconditions with
    | [pl]->
       let fApi = proof_scaffolding#get_function_api fname in
       List.iter fApi#add_postcondition_guarantee pl
    | _ ->
       ()
  with
  | CHFailure p
    | CCHFailure p ->
     ch_error_log#add "postcondition generation" (LBLOCK [STR fname; STR ": "; p])


(* [record_preserved_values fundec env invio]: side-effect guarantee
   preserves-value(( *arg n).f) for every scalar or struct field addressed by
   a pointer parameter (param_deref_term) that has its entry value at every
   return statement of the function, according to the invariants. The
   invariants account for every write that may change the location: writes
   through pointers that may alias it, writes through unknown pointers, and
   calls (frame and argument abstraction). Not recorded for a write-free
   function (functional covers it), nor for an exported function (its callers
   use its declared side effects). *)
let record_preserved_values
      (fundec: fundec)
      (env: c_environment_int)
      (invio: invariant_io_int) =
  let fname = fundec.svar.vname in
  let seqnr (v: CHLanguage.variable_t) = v#getName#getSeqNumber in
  (* the locations (with their term) that have their entry value at the
     exit context ctxt: facts x = x#init *)
  let preserved_at (ctxt: program_context_int): (int * s_term_t) list =
    let locinv = invio#get_location_invariant ctxt in
    List.fold_left (fun acc (inv: invariant_int) ->
        match inv#get_fact with
        | NonRelationalFact (x, FSymbolicExpr (XVar w))
             when env#is_initial_parameter_deref_value w ->
           (try
              if seqnr (env#get_initial_value_variable w) = seqnr x then
                match param_deref_term env w with
                | Some t when not (List.mem_assoc (seqnr w) acc) ->
                   (seqnr w, t) :: acc
                | _ -> acc
              else
                acc
            with CCHFailure _ | Not_found -> acc)
        | _ -> acc) [] locinv#get_invariants in
  if CCHFileContract.file_contract#is_exported_function fname
     || CCHSideEffect.is_write_free fundec then
    ()
  else
    match env#get_exit_contexts with
    | [] -> ()
    | ctxt :: rest ->
       let candidates = preserved_at ctxt in
       let preserved =
         List.fold_left (fun acc c ->
             let p = preserved_at c in
             List.filter (fun (k, _) -> List.mem_assoc k p) acc)
           candidates rest in
       let fApi = proof_scaffolding#get_function_api fname in
       List.iter (fun (_, t) ->
           let xpred = XPreservesValue t in
           begin
             log_diagnostics_result
               ~tag:"record_preserved_values"
               ~msg:fname
               __FILE__ __LINE__
               [p2s (CCHExternalPredicate.xpredicate_to_pretty xpred)];
             fApi#add_sideeffect_guarantee xpred
           end) preserved
