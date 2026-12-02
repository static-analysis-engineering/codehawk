(* =============================================================================
   CodeHawk C Analyzer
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

(* Struct field invariants, assume side: see the interface for a description
   of the scheme and its limits. *)

(* chlib *)
open CHLanguage

(* cchlib *)
open CCHBasicTypes
open CCHFileContract
open CCHLibTypes
open CCHTypesSize
open CCHTypesUtil

(* cchpre *)
open CCHPreTypes

(* cchanalyze *)
open CCHAnalysisTypes


let fenv = CCHFileEnvironment.file_environment


let rec strip_ptr_casts (e: exp) =
  match e with
  | CastE (t, e') when is_pointer_type (fenv#get_type_unrolled t) ->
     strip_ptr_casts e'
  | _ -> e


(* (struct name, field name, properties, field type) of a field read *)
let field_read_invariant (e: exp) =
  match strip_ptr_casts e with
  | Lval (_, offset) when is_field_offset offset ->
     let (f, ckey) = get_field_offset offset in
     let comp = fenv#get_comp ckey in
     let props = global_contract#get_field_invariant comp.cname f in
     if props = [] then
       None
     else
       let ftype =
         match List.find_opt (fun fi -> fi.fname = f) comp.cfields with
         | Some fi -> Some fi.ftype
         | None -> None in
       Some (comp.cname, f, props, ftype)
  | _ -> None


(* field invariant of a symbol "assignedAt#L" with attributes
   ["field"; f; ckey; ...] (created by the symbolic-sets assignment translator
   for an assignment whose right-hand side is a plain field read) *)
let symbol_field_invariant (s: symbol_t) =
  match s#getAttributes with
  | "field" :: f :: ckey :: _ ->
     (try
        let comp = fenv#get_comp (int_of_string ckey) in
        let props = global_contract#get_field_invariant comp.cname f in
        if props = [] then
          None
        else
          let ftype =
            match List.find_opt (fun fi -> fi.fname = f) comp.cfields with
            | Some fi -> Some fi.ftype
            | None -> None in
          Some (comp.cname, f, props, ftype)
      with _ -> None)
  | _ -> None


(* field invariants of all values a local variable may hold at the proof
   obligation location, if each of them was obtained from a field read *)
let local_copy_invariants (poq: po_query_int) (e: exp) =
  match strip_ptr_casts e with
  | Lval (Var (_vname, vid), NoOffset) when vid > 0 ->
     (match poq#env#get_varinfo vid with
      | Ok vinfo when not vinfo.vglob ->
         let symvar = poq#env#mk_program_var vinfo NoOffset SYM_VAR_TYPE in
         (* all initialized-set invariants at the proof obligation location
            (get_invariants only returns facts on the proof obligation's
            check variables) *)
         let invs = poq#get_initialized_set_invariants in
         let is_copy (inv: invariant_int) (v: variable_t) =
           inv#applies_to_var symvar
           || (not v#isTmp && v#getName#getBaseName = vinfo.vname) in
         let sets =
           List.filter_map (fun (inv: invariant_int) ->
               match inv#get_fact with
               | NonRelationalFact (v, FInitializedSet syms)
                    when is_copy inv v -> Some syms
               | _ -> None) invs in
         (match sets with
          | [] -> None
          | syms :: _ ->
             if syms = [] then None
             else
               let finvs = List.map symbol_field_invariant syms in
               if List.for_all Option.is_some finvs then
                 Some (List.filter_map (fun x -> x) finvs)
               else
                 None)
      | _ -> None)
  | _ -> None


let property_of_predicate (p: po_predicate_t) =
  match p with
  | PNotNull e -> Some ("not-null", None, e)
  | PValidMem e -> Some ("valid-mem", None, e)
  | PInScope e -> Some ("in-scope", None, e)
  | PLowerBound (t, e) -> Some ("lower-bound", Some t, e)
  | PUpperBound (t, e) -> Some ("upper-bound", Some t, e)
  | _ -> None


let const_size (t: typ) =
  match byte_size_of_typ fenv t with
  | XprTypes.XConst (XprTypes.IntConst n) -> Some n
  | _ -> None


(* upper-bound(t, p) follows from upper-bound(T, p) for the field's declared
   pointee type T if sizeof(t) <= sizeof(T) *)
let upper_bound_type_ok (potyp: typ option) (ftype: typ option) =
  match potyp, ftype with
  | Some t, Some ft ->
     (match fenv#get_type_unrolled ft with
      | TPtr (tgt, _) ->
         (match const_size t, const_size tgt with
          | Some n1, Some n2 -> n1#leq n2
          | _ -> false)
      | _ -> false)
  | _ -> false


let holds prop potyp (_sname, _f, props, ftype) =
  List.mem prop props
  && (prop <> "upper-bound" || upper_bound_type_ok potyp ftype)


let dependency prop sname f extra =
  let term = NamedConstant ("struct-invariant:" ^ sname ^ "." ^ f ^ extra) in
  let xpred =
    match prop with
    | "not-null" -> XNotNull term
    | _ -> XValidMem term in
  GlobalAssumption xpred


let check_struct_invariant (poq: po_query_int) (p: po_predicate_t): bool =
  if not global_contract#has_struct_invariants then
    false
  else
    match property_of_predicate p with
    | None -> false
    | Some (prop, potyp, e) ->
       match field_read_invariant e with
       | Some ((sname, f, _, _) as inv) when holds prop potyp inv ->
          let deps = DEnvC ([], [dependency prop sname f ""]) in
          let msg =
            prop ^ " of field " ^ sname ^ "." ^ f
            ^ " by struct invariant (global contract)" in
          begin
            poq#record_safe_result deps msg;
            true
          end
       | Some _ -> false
       | None ->
          match local_copy_invariants poq e with
          | Some (_ :: _ as finvs)
               when List.for_all (holds prop potyp) finvs ->
             let temporal = prop = "valid-mem" || prop = "in-scope" in
             if temporal && not poq#function_preserves_all_memory then
               begin
                 poq#set_diagnostic
                   ("struct invariant applies to local copy, but function"
                    ^ " may deallocate memory");
                 false
               end
             else
               let extra = if temporal then "+no-free:" ^ poq#fname else "" in
               let deps =
                 DEnvC ([], List.map (fun (sname, f, _, _) ->
                     dependency prop sname f extra) finvs) in
               let msg =
                 prop ^ " of value read from field(s) "
                 ^ (String.concat ", "
                      (List.map (fun (s, f, _, _) -> s ^ "." ^ f) finvs))
                 ^ " by struct invariant (global contract)"
                 ^ (if temporal then
                      "; function does not deallocate memory"
                    else "") in
               begin
                 poq#record_safe_result deps msg;
                 true
               end
          | _ -> false
