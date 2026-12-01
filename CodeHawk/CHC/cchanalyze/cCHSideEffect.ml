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

(* chutil *)
open CHLogger

(* cchlib *)
open CCHBasicTypes
open CCHFileContract
open CCHFileEnvironment
open CCHLibTypes
open CCHTypesToPretty

(* cchpre *)
open CCHPreTypes
open CCHProofScaffolding

module CA = CCHCaptureAnalysis


let p2s = CHPrettyUtil.pretty_to_string


(* Inferred captures of the pointer parameters of a function that is not
   exported: the smallest set of channels whose capture proof obligations
   (PNoCapture, local supporting proof obligations at the sinks of the parameter)
   are all safe: none if all are safe, ret if only return sinks are not safe, no
   guarantee otherwise. The guarantee is recorded only if the proof obligations
   of the parameter correspond exactly to the sinks found by the capture analysis:
   the absence of a proof obligation is not evidence. Guarantees accumulate
   over the rounds (a parameter may have ret from an earlier round and none
   from a later one); consumers use the strongest. *)
let record_capture_guarantees
      (fundec: fundec) (pos: proof_obligation_int list) =
  let fname = fundec.svar.vname in
  if file_contract#is_exported_function fname then
    ()
  else
    let fApi = proof_scaffolding#get_function_api fname in
    let params =
      List.filter (fun (vinfo: varinfo) ->
          match file_environment#get_type_unrolled vinfo.vtype with
          | TPtr _ -> true
          | _ -> false) fundec.sdecls#get_formals in
    let key (k: CA.capture_sink_kind_t) (e: exp) (line: int) =
      (CA.capture_sink_kind_tag k, p2s (exp_to_pretty e), line) in
    List.iter (fun (vinfo: varinfo) ->
        let ncpos =
          List.filter_map (fun (po: proof_obligation_int) ->
              match po#get_predicate with
              | PNoCapture (pv, e, k) when pv.vid = vinfo.vid -> Some (po, e, k)
              | _ -> None) pos in
        let created =
          List.sort Stdlib.compare
            (List.map (fun (po, e, k) -> key k e po#get_location.line) ncpos) in
        let an = CA.analyze_function_captures fundec (CA.CSeedParameter vinfo.vid) in
        let expected =
          List.sort Stdlib.compare
            (List.map (fun (s: CA.capture_sink_t) ->
                 key s.CA.cs_kind s.CA.cs_value s.CA.cs_location.line) an#sinks) in
        if created <> expected then
          log_diagnostics_result
            ~tag:"record_capture_guarantees"
            ~msg:fname
            __FILE__ __LINE__
            ["parameter " ^ vinfo.vname
             ^ ": proof obligations do not match the capture sinks; no guarantee"]
        else
          let notsafe =
            List.filter (fun (po, _, _) -> po#get_status <> Green) ncpos in
          let channels =
            match notsafe with
            | [] -> Some CapNone
            | _ when List.for_all (fun (_, _, k) ->
                         match k with CA.CSReturn -> true | _ -> false) notsafe ->
               Some CapReturn
            | _ -> None in
          match channels with
          | Some c ->
             let g = XCaptures (ArgValue (ParFormal vinfo.vparam, ArgNoOffset), c) in
             begin
               log_diagnostics_result
                 ~tag:"record_capture_guarantees"
                 ~msg:fname
                 __FILE__ __LINE__
                 [p2s (CCHExternalPredicate.xpredicate_to_pretty g)];
               fApi#add_sideeffect_guarantee g
             end
          | None -> ()) params
