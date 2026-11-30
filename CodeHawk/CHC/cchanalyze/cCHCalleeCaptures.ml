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


(* cchlib *)
open CCHFileContract
open CCHFileEnvironment
open CCHFunctionSummary
open CCHLibTypes

(* cchpre *)
open CCHProofScaffolding


type capture_source_t =
  | CapFromSummary
  | CapFromDeclared
  | CapFromContract
  | CapFromGuarantee


let capture_source_to_string (s: capture_source_t) =
  match s with
  | CapFromSummary -> "summary"
  | CapFromDeclared -> "declared"
  | CapFromContract -> "contract"
  | CapFromGuarantee -> "guarantee"


let get_summary (fname: string): function_summary_t option =
  if file_environment#has_external_header fname then
    let header = file_environment#get_external_header fname in
    if function_summary_library#has_summary header fname then
      Some (function_summary_library#get_summary fname)
    else
      None
  else if function_summary_library#has_builtin_summary fname then
    Some (function_summary_library#get_summary fname)
  else
    None


let callee_conditions
      ~(caller: string) (fname: string) (fvid: int)
    : (capture_source_t * xpredicate_t list * xpredicate_t list) =
  match get_summary fname with
  | Some fs ->
     (CapFromSummary,
      List.map fst fs.fs_sideeffects,
      List.map fst (fs.fs_postconditions @ fs.fs_error_postconditions))
  | None ->
     let contractposts () =
       if file_contract#has_function_contract fname then
         let fc = file_contract#get_function_contract fname in
         fc#get_postconditions @ fc#get_error_postconditions
       else
         [] in
     if file_contract#is_exported_function fname then
       (CapFromDeclared, file_contract#get_declared_captures fname,
        contractposts ())
     else if file_contract#has_function_contract fname then
       let fc = file_contract#get_function_contract fname in
       (CapFromContract, fc#get_sideeffects, contractposts ())
     else
       let callsites =
         List.filter (fun (cs: CCHPreTypes.direct_callsite_int) ->
             cs#get_callee.CCHBasicTypes.vid = fvid)
           (proof_scaffolding#get_direct_callsites caller) in
       let sa =
         List.concat_map (fun (cs: CCHPreTypes.direct_callsite_int) ->
             List.map fst cs#get_sideassumes) callsites in
       let pa =
         List.concat_map (fun (cs: CCHPreTypes.direct_callsite_int) ->
             List.map fst cs#get_postassumes) callsites in
       (CapFromGuarantee, sa, pa)


let callee_captures
      ~(caller: string) (fname: string) (fvid: int) (j: int)
    : (capture_channels_t * xpredicate_t * xpredicate_t list * capture_source_t)
        option =
  let (source, sides, posts) = callee_conditions ~caller fname fvid in
  let rank c = match c with CapNone -> 0 | CapReturn -> 1 | CapAll -> 2 in
  List.fold_left (fun acc s ->
      match (acc, s) with
      | (Some (c0, _, _, _), XCaptures (ArgValue (ParFormal i, ArgNoOffset), c))
           when i = j && rank c < rank c0 -> Some (c, s, posts, source)
      | (None, XCaptures (ArgValue (ParFormal i, ArgNoOffset), c)) when i = j ->
         Some (c, s, posts, source)
      | _ -> acc) None sides
