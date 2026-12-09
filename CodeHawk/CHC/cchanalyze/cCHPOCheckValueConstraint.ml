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

(* chlib *)
open CHNumerical

(* chutil *)
open CHLogger
open CHPrettyUtil

(* xprlib *)
open Xprt
open XprTypes
open XprToPretty
open XprUtil
open Xsimplify

(* cchlib *)
open CCHBasicTypes
open CCHTypesToPretty
open CCHTypesUtil

(* cchpre *)
open CCHPreTypes

(* cchanalyze *)
open CCHAnalysisTypes

module TR = CHTraceResult


let x2p = xpr_formatter#pr_expr
let p2s = pretty_to_string
let x2s x = p2s (x2p x)
let e2p   = exp_to_pretty
let e2s e = p2s (e2p e)

class value_constraint_checker_t
        (poq:po_query_int)
        (e:exp)
        (_invs:invariant_int list) =
object (self)

  method private mk_safe_constraint (op: binop) (x1: xpr_t) (x2: xpr_t) =
    XOp (binop_to_xop op, [x1; x2])

  method private mk_violation_constraint (op: binop) (x1: xpr_t) (x2: xpr_t) =
    let xop = binop_to_xop (reverse_relational_operator op) in
    XOp (xop, [x1; x2])

  (* ----------------------------- safe ------------------------------------- *)

  method private inv_vc_safe op (vinfo: varinfo) (n: numerical_t) =
    let values = poq#get_vinfo_offset_values vinfo in
    let _ = poq#set_vinfo_diagnostic_invariants vinfo in
    let r =
      List.fold_left (fun acc (inv, offset) ->
          match acc with
          | Some _ -> acc
          | _ ->
             match offset with
             | NoOffset ->
                begin
                  match op with
                  | Le | Lt ->
                     begin
                       match inv#upper_bound_xpr with
                       | Some x ->
                          self#xpr_safe op [inv#index] x (num_constant_expr n)
                       | _ -> None
                     end
                  | Ge | Gt ->
                     begin
                       match inv#lower_bound_xpr with
                       | Some x ->
                          self#xpr_safe op [inv#index] x (num_constant_expr n)
                       | _ -> None
                     end
                  | Eq | Ne ->
                     begin
                       match inv#expr with
                       | Some x ->
                          self#xpr_safe op [inv#index] x (num_constant_expr n)
                       | _ -> None
                     end
                  | _ -> None
                end
             | _ -> None) None values in
    r

  method private xpr_safe
                   (op: binop) (invindices: int list) (x1: xpr_t) (x2: xpr_t) =
    let xconstraint = self#mk_safe_constraint op x1 x2 in
    let sconstraint = simplify_xpr xconstraint in
    if is_true sconstraint then
      let deps = DLocal invindices in
      let msg =
        "values: "
        ^ (x2s x1)
        ^ " and: "
        ^ (x2s x2)
        ^ " satisfy constraint: "
        ^ (x2s xconstraint) in
      Some (deps,msg)
    else
      begin
        poq#set_diagnostic ("remaining constraint: " ^ (x2s sconstraint));
        None
      end

  method private inv_vv_safe (op: binop) (vinfo1: varinfo) (vinfo2: varinfo) =
    let v1values = poq#get_vinfo_offset_values vinfo1 in
    let v2values = poq#get_vinfo_offset_values vinfo2 in
    let _ = poq#set_vinfo_diagnostic_invariants vinfo1 in
    let _ = poq#set_vinfo_diagnostic_invariants vinfo2 in
    List.fold_left (fun acc1 (inv1, _offset1) ->
        match acc1 with
        | Some _ -> acc1
        | _ ->
           List.fold_left (fun acc2 (inv2, _offset2) ->
               match acc2 with
               | Some _ -> acc2
               | _ ->
                  match (inv1#expr, inv2#expr) with
                  | (Some x1, Some x2) ->
                     self#xpr_safe op [inv1#index; inv2#index] x1 x2
                  | _ -> None) acc1 v2values) None v1values

  method private inv_vcc_safe
                   (op1: binop)
                   (xop2: xop_t)
                   (vinfo: varinfo)
                   (c1: numerical_t)
                   (c2: numerical_t) =
    let vvalues = poq#get_vinfo_offset_values vinfo in
    let _ = poq#set_vinfo_diagnostic_invariants vinfo in
    List.fold_left (fun acc (inv, _offset) ->
        match acc with
        | Some _ -> acc
        | _ ->
           match inv#expr with
           | Some x ->
              let xpr = XOp (xop2, [x; XConst (IntConst c1)])  in
              self#xpr_safe op1 [inv#index] xpr (XConst (IntConst c2))
           | _ -> None) None vvalues

  (* ------------------- contract postconditions ---------------------------- *)

  (* the returned value r satisfies r op c: an error return, at which a
     postcondition that holds in the success outcome only need not hold *)
  method private error_return_safe (op: binop) (c: numerical_t) =
    let invs = poq#get_invariants CCHPOPredicate.value_constraint_return_index in
    let _ =
      poq#set_diagnostic_invariants CCHPOPredicate.value_constraint_return_index in
    let cx = num_constant_expr c in
    let holds (x: xpr_t) (xop: xop_t) =
      is_true (simplify_xpr (XOp (xop, [x; cx]))) in
    List.fold_left (fun acc (inv: invariant_int) ->
        match acc with
        | Some _ -> acc
        | None ->
           let lb = inv#lower_bound_xpr in
           let ub = inv#upper_bound_xpr in
           let ok =
             (match inv#expr with
              | Some x -> holds x (binop_to_xop op)
              | None -> false)
             || (match (op, lb, ub) with
                 | (Ne, _, Some u) when holds u XLt -> true
                 | (Ne, Some l, _) when holds l XGt -> true
                 | (Lt, _, Some u) -> holds u XLt
                 | (Le, _, Some u) -> holds u XLe
                 | (Gt, Some l, _) -> holds l XGt
                 | (Ge, Some l, _) -> holds l XGe
                 | _ -> false) in
           if ok then
             Some (DLocal [inv#index],
                   "error return: the returned value satisfies "
                   ^ (binop_to_print_string op) ^ " " ^ c#toString
                   ^ "; the postcondition holds in the success outcome only")
           else
             None) None invs

  (* x is the initial value of formal vid (the argument value) *)
  method private is_initial_formal_value (vid: int) (x: xpr_t) =
    let env = poq#env in
    match x with
    | XVar w when env#is_initial_parameter_value w ->
       (match env#get_initial_parameter_vinfo w with
        | (vinfo, NoOffset) -> vinfo.vid = vid
        | _ -> false)
    | _ -> false

  (* the value of formal vid at this location is its initial value *)
  method private formal_has_initial_value (vid: int) (argindex: int) =
    if CCHUnmodifiedFormals.is_unmodified_formal poq#fname vid then
      Some []
    else
      List.fold_left (fun acc (inv: invariant_int) ->
          match acc with
          | Some _ -> acc
          | None ->
             match inv#expr with
             | Some x when self#is_initial_formal_value vid x -> Some [inv#index]
             | _ -> None) None (poq#get_invariants argindex)

  (* the return value v of a call to the const function f with as argument
     the initial value of formal vid: v = f(vid) at any point, as f is const
     (its result depends only on its argument). The argument of the call is
     the initial value of vid if its value, as recorded with v, is, or if
     the argument expression is vid and vid is never modified. *)
  method private call_term_value
                   (f: string) (vid: int) (v: CHLanguage.variable_t) =
    let env = poq#env in
    if env#is_function_return_value v then
      let callee = env#get_callvar_callee v in
      if callee.vname = f then
        let ctxt = env#get_callvar_context v in
        let fname = poq#fname in
        let scaffolding = CCHProofScaffolding.proof_scaffolding in
        if scaffolding#has_direct_callsite fname ctxt then
          let callsite = scaffolding#get_direct_callsite fname ctxt in
          let rec strip e = match e with CastE (_, e1) -> strip e1 | _ -> e in
          let argok =
            (match env#get_callvar_args v with
             | [Some xa] -> self#is_initial_formal_value vid xa
             | _ -> false)
            || (match List.map strip callsite#get_arguments with
                | [Lval (Var (_, avid), NoOffset)] ->
                   avid = vid && CCHUnmodifiedFormals.is_unmodified_formal fname vid
                | _ -> false) in
          if argok
             && List.exists (fun (p, _) ->
                    p = CCHLibTypes.XConstFunction) callsite#get_sideassumes then
            Some callee
          else
            None
        else
          None
      else
        None
    else
      None

  (* e1 op f(a) for ( *formal).field e1 with an unmodified base pointer, and
     a, the call-term argument, a formal with its initial value: established
     if an upper bound of e1 is less than (or equal to) the return value of
     a call to f with the same argument *)
  method private call_term_relation_safe (rel: exp) =
    match rel with
    | BinOp ((Lt | Le) as op,
             (Lval (Mem base, _) as e1),
             CnApp (name, [Some (Lval (Var (_, avid), NoOffset))], _), _) ->
       let basevid =
         let rec strip e = match e with CastE (_, e1) -> strip e1 | _ -> e in
         match strip base with
         | Lval (Var (_, bvid), NoOffset) -> Some bvid
         | _ -> None in
       (match (CCHPOPredicate.call_term_function name, basevid) with
        | (Some f, Some bvid)
             when CCHUnmodifiedFormals.is_unmodified_formal poq#fname bvid ->
           (match self#formal_has_initial_value
                    avid (CCHPOPredicate.value_constraint_rhs_index) with
            | Some argdeps ->
               let invs =
                 poq#get_invariants CCHPOPredicate.value_constraint_lhs_index in
               let _ =
                 poq#set_diagnostic_invariants
                   CCHPOPredicate.value_constraint_lhs_index in
               (* x op v, directly, or for a constant x by the lower bound
                  of v *)
               let bound_ok (x: xpr_t) (v: CHLanguage.variable_t) =
                 let diff_ok =
                   (* x - v is a constant d with d op 0 *)
                   match simplify_xpr (XOp (XMinus, [x; XVar v])) with
                   | XConst (IntConst d) ->
                      (match op with
                       | Lt -> d#lt numerical_zero
                       | Le -> d#leq numerical_zero
                       | _ -> false)
                   | _ -> false in
                 if diff_ok
                    || is_true
                         (simplify_xpr (XOp (binop_to_xop op, [x; XVar v])))
                 then
                   Some []
                 else
                   match x with
                   | XConst (IntConst _) ->
                      List.fold_left (fun acc (vinv: invariant_int) ->
                          match acc with
                          | Some _ -> acc
                          | None ->
                             match vinv#lower_bound_xpr with
                             | Some lb when
                                    is_true
                                      (simplify_xpr
                                         (XOp (binop_to_xop op, [x; lb]))) ->
                                Some [vinv#index]
                             | _ -> None) None (poq#get_var_invariants v)
                   | _ -> None in
               (* the upper bound of e1: a disjunction of conjunctions of
                  bounds; every disjunct must have a bound that satisfies the
                  relation *)
               let alternatives (inv: invariant_int) =
                 match inv#upper_bound_xpr with
                 | Some x -> Some [[x]]
                 | None -> inv#pepr_upper_bound in
               List.fold_left (fun acc (inv: invariant_int) ->
                   match acc with
                   | Some _ -> acc
                   | None ->
                      match alternatives inv with
                      | None | Some [] -> None
                      | Some alts ->
                         let vars =
                           List.sort_uniq (fun (a: CHLanguage.variable_t) b -> a#compare b)
                             (List.concat_map variables_in_expr
                                (List.concat alts)) in
                         List.fold_left (fun acc2 v ->
                             match acc2 with
                             | Some _ -> acc2
                             | None ->
                                match self#call_term_value f avid v with
                                | None -> None
                                | Some callee ->
                                   let altdeps =
                                     List.map (fun alt ->
                                         List.fold_left (fun a x ->
                                             match a with
                                             | Some _ -> a
                                             | None -> bound_ok x v) None alt)
                                       alts in
                                   if List.for_all Option.is_some altdeps then
                                     let deps =
                                       List.sort_uniq Stdlib.compare
                                         ((inv#index :: argdeps)
                                          @ (List.concat_map Option.get altdeps)) in
                                     Some
                                       (DEnvC
                                          (deps,
                                           [PostAssumption
                                              (callee.vid,
                                               CCHLibTypes.XConstFunction)]),
                                        "upper bound of " ^ (e2s e1) ^ " "
                                        ^ (binop_to_print_string op) ^ " "
                                        ^ (p2s v#toPretty)
                                        ^ ", the result of a call of the const "
                                        ^ "function " ^ f ^ " with the same "
                                        ^ "argument")
                                   else
                                     None) None vars) None invs
            | None -> None)
        | _ -> None)
    | _ -> None

  (* e1 op initial-value(p): a return-site postcondition over the argument
     value of a formal p that may be modified in the body (issue 111); p's
     value on entry is its initial-value variable (scalar formals only). e1
     is a constant or a variable: its value, or for < and <= its upper bound,
     must satisfy the relation with the initial value. *)
  method private initial_value_relation_safe
                   (op: binop) (e1: exp) (vid2: int) =
    let env = poq#env in
    match env#get_varinfo vid2 with
    | Error _ -> None
    | Ok vinfo2 ->
       match env#get_scalar_formal_initial_value
               vinfo2 CHLanguage.NUM_VAR_TYPE with
       | None -> None
       | Some w ->
          let x2 = XVar w in
          let candidates: (int list * xpr_t) list =
            match e1 with
            | Const (CInt (i64, _, _)) ->
               [([], XConst (IntConst (mkNumericalFromInt64 i64)))]
            | Lval (Var (_, vid1), NoOffset) when vid1 > 0 ->
               (match env#get_varinfo vid1 with
                | Error _ -> []
                | Ok vinfo1 ->
                   let _ = poq#set_vinfo_diagnostic_invariants vinfo1 in
                   List.concat_map (fun (inv, _offset) ->
                       let exact =
                         match inv#expr with
                         | Some x -> [([inv#index], x)]
                         | None -> [] in
                       let ub =
                         match (op, inv#upper_bound_xpr) with
                         | ((Lt | Le), Some x) -> [([inv#index], x)]
                         | _ -> [] in
                       exact @ ub) (poq#get_vinfo_offset_values vinfo1))
            | _ -> [] in
          let direct =
            List.fold_left (fun acc (deps, x1) ->
                match acc with
                | Some _ -> acc
                | None -> self#xpr_safe op deps x1 x2) None candidates in
          (* a constant c op initial value: by a lower bound of the initial
             value at this location *)
          match (direct, op, e1) with
          | (Some _, _, _) -> direct
          | (None, (Lt | Le), Const (CInt (i64, _, _))) ->
             let c = XConst (IntConst (mkNumericalFromInt64 i64)) in
             List.fold_left (fun acc (inv: invariant_int) ->
                 match acc with
                 | Some _ -> acc
                 | None ->
                    match inv#lower_bound_xpr with
                    | Some lb ->
                       (match self#xpr_safe op [inv#index] c lb with
                        | Some (deps, _) ->
                           Some (deps,
                                 (x2s c) ^ " " ^ (binop_to_print_string op)
                                 ^ " lower bound " ^ (x2s lb)
                                 ^ " of the initial value of "
                                 ^ vinfo2.vname)
                        | None -> None)
                    | None -> None) None (poq#get_var_invariants w)
          | _ -> None

  method check_contract_post_safe =
    let r =
      match e with
      | BinOp (LOr, BinOp (op, _, Const (CInt (i64, _, _)), _), rel, _) ->
         (match self#error_return_safe op (mkNumericalFromInt64 i64) with
          | Some r -> Some r
          | None -> self#call_term_relation_safe rel)
      | BinOp (_, _, CnApp _, _) -> self#call_term_relation_safe e
      | _ -> None in
    match r with
    | Some (deps, msg) ->
       begin
         poq#record_safe_result deps msg;
         true
       end
    | None -> false

  method check_safe =
    match e with
    | BinOp (op, Lval (Var (_vname, vid), NoOffset), Const (CInt (i64, _, _)), _)
         when vid > 0 ->
       TR.tfold
         ~ok:(fun vinfo ->
           let _ = poq#set_vinfo_diagnostic_invariants vinfo in
           begin
             match self#inv_vc_safe op vinfo (mkNumericalFromInt64 i64) with
             | Some (deps, msg) ->
                begin
                  poq#record_safe_result deps msg;
                  true
                end
             | _ -> false
           end)
         ~error:(fun err ->
           begin
             log_diagnostics_result
               ~tag:"inv_vcc_safe"
               ~msg:poq#env#get_functionname
               __FILE__ __LINE__
               [String.concat ", " err];
             false
           end)
         (poq#env#get_varinfo vid)
    | BinOp (op1,
             BinOp (op2,Lval (Var (_vname, vid), NoOffset),
                    Const (CInt (i64_1, _, _)), _),
             Const (CInt (i64_2,_,_)),_) when vid > 0 ->
       TR.tfold
       ~ok:(fun vinfo ->
         let _ = poq#set_vinfo_diagnostic_invariants vinfo in
         begin
           match self#inv_vcc_safe
                   op1 (binop_to_xop op2) vinfo
                   (mkNumericalFromInt64 i64_1) (mkNumericalFromInt64 i64_2) with
           | Some (deps, msg) ->
              begin
                poq#record_safe_result deps msg;
                true
              end
           | _ -> false
         end)
       ~error:(fun err ->
         begin
           log_diagnostics_result
             ~tag:poq#env#get_functionname
             ~msg:"check_safe"
             __FILE__ __LINE__
             [String.concat ", " err];
           false
         end)
       (poq#env#get_varinfo vid)
    | BinOp (op,
             Lval (Var (_vname1, vid1), NoOffset),
             Lval (Var (_vname2, vid2), NoOffset), _typ)
         when vid1 > 0 && vid2 > 0->
       TR.tfold
         ~ok:(fun vinfo1 ->
           TR.tfold
              ~ok:(fun vinfo2 ->
                let _ = poq#set_vinfo_diagnostic_invariants vinfo1 in
                let _ = poq#set_vinfo_diagnostic_invariants vinfo2 in
                begin
                  match self#inv_vv_safe op vinfo1 vinfo2 with
                  | Some (deps,msg) ->
                     begin
                       poq#record_safe_result deps msg;
                       true
                     end
                  | _ -> false
                end)
              ~error:(fun err ->
                begin
                  log_diagnostics_result
                    ~tag:"check_safe"
                    ~msg:poq#env#get_functionname
                    __FILE__ __LINE__
                    [String.concat ", " err];
                  false
                end)
              (poq#env#get_varinfo vid2))
         ~error:(fun err ->
           begin
             log_diagnostics_result
               ~tag:"check_safe"
               ~msg:poq#env#get_functionname
               __FILE__ __LINE__
               [String.concat ", " err];
             false
           end)
         (poq#env#get_varinfo vid1)
    | BinOp (op, e1, e2, _)
         when Option.is_some (CCHPOPredicate.initial_value_formal e2) ->
       let (_, vid2) = Option.get (CCHPOPredicate.initial_value_formal e2) in
       (match self#initial_value_relation_safe op e1 vid2 with
        | Some (deps, msg) ->
           begin
             poq#record_safe_result deps msg;
             true
           end
        | None -> false)
    | _ -> false

  (* ----------------------- violation -------------------------------------- *)

  method private xpr_implies_violation
                   (invindices: int list)
                   (op: binop)
                   (x1: xpr_t)
                   (x2: xpr_t) =
    let safeconstraint = self#mk_safe_constraint op x1 x2 in
    let vconstraint = self#mk_violation_constraint op x1 x2 in
    let sconstraint = simplify_xpr vconstraint in
    if is_true sconstraint then
      let deps = DLocal invindices in
      let msg =
        "values "
        ^ (x2s x1)
        ^ " and: "
        ^ (x2s x2)
        ^ " violate constraint: "
        ^ (x2s safeconstraint) in
      Some (deps,msg)
    else
      match x1 with
      | XVar v when poq#env#is_tainted_value v && not (occurs_check v x2) ->
         begin
           match poq#get_witness vconstraint v with
           | Some violationvalue ->
              let (s,callee,pc) = poq#get_tainted_value_origin v in
              let deps = DEnvC (invindices, [PostAssumption (callee.vid,pc)]) in
              let msg =
                s ^ " choose value: " ^ (x2s violationvalue)
                ^ " to violate the safety constraint: "
                ^ (x2s safeconstraint) in
              Some (deps,msg)
           | _ -> None
         end
      | _ ->
         match x1 with
         | XOp (_, [XVar v; xx1])
              when poq#env#is_tainted_value v && not (occurs_check v xx1)
                   && not (occurs_check v x2) ->
            begin
              match poq#get_witness vconstraint v with
              | Some violationvalue ->
                 let (s,callee,pc) = poq#get_tainted_value_origin v in
                 let deps =
                   DEnvC (invindices,[PostAssumption (callee.vid, pc)]) in
                 let msg =
                   s
                   ^ " choose value: "
                   ^ (x2s violationvalue)
                   ^ " to violate the safety constraint: "
                   ^ (x2s safeconstraint) in
                 Some (deps, msg)
              | _ -> None
            end
         | _ ->
            match x2 with
            | XVar v when poq#env#is_tainted_value v && not (occurs_check v x1) ->
               begin
                 match poq#get_witness vconstraint v with
                 | Some violationvalue ->
                    let (s,callee,pc) = poq#get_tainted_value_origin v in
                    let deps =
                      DEnvC (invindices, [PostAssumption (callee.vid, pc)]) in
                    let msg =
                      s
                      ^ " choose value: "
                      ^ (x2s violationvalue)
                      ^ " to violate the safety constraint: "
                      ^ (x2s safeconstraint) in
                    Some (deps, msg)
                 | _ -> None
               end
            | _ -> None

  method  private xpr_list_implies_violation
                    (invindices: int list) (op: binop) ll xn =
    List.fold_left (fun acc x ->
        match acc with
        | Some _ -> acc
        | _ -> self#xpr_implies_violation invindices op x xn) None ll

  method private inv_vc_violation
                   (op: binop) (vinfo: varinfo) (n: numerical_t) =
    let values = poq#get_vinfo_offset_values vinfo in
    let xn = num_constant_expr n in
    List.fold_left (fun acc (inv,offset) ->
        match acc with
        | Some _ -> acc
        | _ ->
           match offset with
           | NoOffset ->
              begin
                match inv#expr with
                | Some x ->
                   begin
                     match self#xpr_implies_violation [inv#index] op x xn with
                     | Some r -> Some  r
                     | _ ->
                        match inv#lower_bound_xpr_alternatives with
                        | Some [] -> None
                        | Some ll ->
                           begin
                             match self#xpr_list_implies_violation
                                     [inv#index] op ll xn with
                             | Some r -> Some r
                             | _ ->
                                match inv#upper_bound_xpr_alternatives with
                                | Some [] -> None
                                | Some lu ->
                                   begin
                                     match self#xpr_list_implies_violation
                                             [inv#index] op lu xn with
                                     | Some r -> Some r
                                     | _ -> None
                                   end
                                | _ -> None
                           end
                        | _ -> None
                   end
                | _ ->
                   match inv#lower_bound_xpr with
                   | None -> None
                   | Some x ->
                      match self#xpr_implies_violation [inv#index] op x xn with
                      | Some r -> Some r
                      | _ ->
                         match inv#lower_bound_xpr_alternatives with
                         | Some [] -> None
                         | Some ll ->
                            begin
                              match self#xpr_list_implies_violation
                                      [inv#index] op ll xn with
                              | Some r -> Some r
                              | _ ->
                                 match inv#upper_bound_xpr_alternatives with
                                 | Some [] -> None
                                 | Some lu ->
                                    begin
                                      match self#xpr_list_implies_violation
                                              [inv#index] op lu xn with
                                      | Some r -> Some r
                                      | _ -> None
                                    end
                                 | _ -> None
                            end
                         | _ -> None
              end
           | _ -> None) None values

  method private inv_vcc_violation
                   (op1: binop)
                   (op2: xop_t)
                   (vinfo: varinfo)
                   (c1: numerical_t)
                   (c2: numerical_t) =
    let vvalues = poq#get_vinfo_offset_values vinfo in
    List.fold_left  (fun acc (inv, _offset) ->
        match acc with
        | Some _ ->  acc
        | _ ->
           match inv#expr with
           | Some x ->
              let xpr = XOp (op2, [x; XConst (IntConst c1)])  in
              self#xpr_implies_violation [inv#index] op1 xpr (XConst (IntConst c2))
           | _ -> None) None vvalues

  method private inv_cvc_violation
                   (op1: binop)
                   (op2: xop_t)
                   (vinfo: varinfo)
                   (c1: numerical_t)
                   (c2: numerical_t) =
    let vvalues = poq#get_vinfo_offset_values vinfo in
    List.fold_left (fun acc (inv, _offset) ->
        match acc with
        | Some _ -> acc
        | _ ->
           match inv#expr with
           | Some x ->
              let xpr = XOp (op2, [XConst (IntConst c1); x]) in
              self#xpr_implies_violation [inv#index] op1 xpr (XConst (IntConst c2))
           | _ -> None) None vvalues

  method private inv_vv_violation
                   (op: binop) (vinfo1: varinfo) (vinfo2: varinfo) =
    let v1values = poq#get_vinfo_offset_values vinfo1 in
    let v2values = poq#get_vinfo_offset_values vinfo2 in
    List.fold_left (fun acc1 (inv1,offset1) ->
        match acc1 with
        | Some  _ -> acc1
        | _ ->
           match offset1 with
           | NoOffset ->
              List.fold_left (fun acc2 (inv2,offset2) ->
                  match acc2 with
                  | Some _ -> acc2
                  | _ ->
                     match offset2 with
                     | NoOffset ->
                        begin
                          match (inv1#expr,inv2#expr) with
                          | (Some x1, Some x2) ->
                             begin
                               match self#xpr_implies_violation
                                       [inv1#index; inv2#index] op x1 x2 with
                               | Some r -> Some r
                               | _ -> None
                             end
                          | _ -> None
                        end
                     | _ -> None) acc1 v2values
           | _ -> None) None v1values

  method check_violation =
    match e with
    | BinOp (op, Lval (Var (_vname, vid), NoOffset), Const (CInt (i64, _, _)), _)
         when vid > 0 ->
       TR.tfold
         ~ok:(fun vinfo ->
           begin
             match self#inv_vc_violation op vinfo (mkNumericalFromInt64 i64) with
             | Some (deps, msg) ->
                begin
                  poq#record_violation_result deps msg;
                  true
                end
             | _ -> false
           end)
         ~error:(fun err ->
           begin
             log_diagnostics_result
               ~tag:"check_violation"
               ~msg:poq#env#get_functionname
               __FILE__ __LINE__
               [String.concat ", " err];
             false
           end)
         (poq#env#get_varinfo vid)
    | BinOp (op1,
             BinOp (op2,
                    Lval (Var (_vname, vid), NoOffset),
                    Const (CInt (i64_1, _, _)), _),
             Const (CInt (i64_2, _, _)), _) when vid > 0 ->
       TR.tfold
         ~ok:(fun vinfo ->
           begin
             match self#inv_vcc_violation
                     op1
                     (binop_to_xop op2)
                     vinfo
                     (mkNumericalFromInt64 i64_1)
                     (mkNumericalFromInt64 i64_2) with
             | Some (deps, msg) ->
                begin
                  poq#record_violation_result deps msg;
                  true
                end
             | _ -> false
           end)
         ~error:(fun err ->
           begin
             log_diagnostics_result
               ~tag:"check_violation"
               ~msg:poq#env#get_functionname
               __FILE__ __LINE__
               [String.concat ", " err];
             false
           end)
         (poq#env#get_varinfo vid)

    | BinOp (op1,
             BinOp (op2,
                    Const (CInt (i64_1,_,_)),
                    Lval (Var (_vname, vid), NoOffset), _),
             Const (CInt (i64_2, _, _)), _) when vid > 0 ->
       TR.tfold
         ~ok:(fun vinfo ->
           begin
             match self#inv_cvc_violation
                     op1
                     (binop_to_xop op2)
                     vinfo
                     (mkNumericalFromInt64 i64_1)
                     (mkNumericalFromInt64 i64_2) with
             | Some (deps, msg) ->
                begin
                  poq#record_violation_result deps msg;
                  true
                end
             | _ -> false
           end)
         ~error:(fun err ->
           begin
             log_diagnostics_result
               ~tag:"check_violation"
               ~msg:poq#env#get_functionname
               __FILE__ __LINE__
               [String.concat ", " err];
             false
           end)
         (poq#env#get_varinfo vid)

    | BinOp (op,
             Lval (Var (_vname1, vid1),NoOffset),
             Lval (Var (_vname2, vid2),NoOffset), _typ)
         when vid1 > 0 && vid2 > 0 ->
       TR.tfold
         ~ok:(fun vinfo1 ->
           TR.tfold
             ~ok:(fun vinfo2 ->
               begin
                 match self#inv_vv_violation op vinfo1 vinfo2 with
                 | Some (deps,msg) ->
                    begin
                      poq#record_violation_result deps msg;
                      true
                    end
                 | _  -> false
               end)
             ~error:(fun err ->
               begin
                 log_diagnostics_result
                   ~tag:"check_violation"
                   ~msg:poq#env#get_functionname
                   __FILE__ __LINE__
                   [String.concat ", " err];
                 false
               end)
             (poq#env#get_varinfo vid2))
         ~error:(fun err ->
           begin
             log_diagnostics_result
               ~tag:"check_violation"
               ~msg:poq#env#get_functionname
               __FILE__ __LINE__
               [String.concat ", " err];
             false
           end)
       (poq#env#get_varinfo vid1)
    | _ -> false

  (* ----------------------- delegation ------------------------------------- *)
  method check_delegation =
    match e with
    | BinOp (op, e1, Const (CInt (i64, ik, txt)), t) ->
       let invs = poq#get_exp_invariants e1 in
       List.fold_left (fun acc inv ->
           acc ||
             match inv#expr with
             | Some x when poq#is_api_expression x ->
                let a = poq#get_api_expression x in
                let c = BinOp (op,a,Const (CInt (i64,ik,txt)),t) in
                let pred = PValueConstraint c in
                let deps = DEnvC ([inv#index],[ApiAssumption pred])  in
                let msg = "constraint " ^ (e2s e) ^ " delegated to the api" in
                begin
                  poq#record_safe_result deps msg;
                  true
                end
             | _ -> false) false invs
    | _ -> false
end


let check_value_constraint (poq:po_query_int) (e:exp) =
  let invs = poq#get_invariants 1 in
  let _ = poq#set_diagnostic_invariants 1 in
  let checker = new value_constraint_checker_t poq e invs in
  checker#check_contract_post_safe
  || checker#check_safe
  || checker#check_violation
  || checker#check_delegation
