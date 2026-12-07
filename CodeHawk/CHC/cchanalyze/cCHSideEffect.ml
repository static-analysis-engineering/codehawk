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


(* A function is write-free if it modifies no object that outlives its
   execution: every assignment is to a local variable or formal whose address
   is not taken, and it contains no call, no inline assembly, and no
   (MSVC) try statements. The check is syntactic and conservative; it does not
   depend on any invariant, so it is not affected by aliasing between the
   memory reachable from different pointers. *)
let is_write_free (fundec: fundec): bool =
  let localvids =
    List.filter_map (fun (v: varinfo) ->
        if v.vaddrof || v.vglob then None else Some v.vid)
      (fundec.sdecls#get_formals @ fundec.sdecls#get_locals) in
  let instr_ok (i: instr) =
    match i with
    | Set ((Var (_, vid), _), _, _) -> List.mem vid localvids
    | Set _ -> false
    | Call _ | Asm _ -> false
    | VarDecl _ -> true in
  let rec block_ok (b: block) = List.for_all stmt_ok b.bstmts
  and stmt_ok (s: stmt) =
    match s.skind with
    | Instr l -> List.for_all instr_ok l
    | Return _ | Goto _ | ComputedGoto _ | Break _ | Continue _ -> true
    | If (_, b1, b2, _) -> block_ok b1 && block_ok b2
    | Switch (_, b, _, _) | Loop (b, _, _, _) | Block b -> block_ok b
    | TryFinally _ | TryExcept _ -> false in
  block_ok fundec.sbody


(* A function is const (GCC const) if it is write-free and its result
   depends only on the values of its arguments: every variable it reads is
   one of its formals or locals (no globals: their values may change between
   calls), and it reads no memory through a pointer (no Mem lvalue). Since a
   write-free function has no calls, it calls no non-const function. The
   check is syntactic and conservative (const-qualified globals are not
   recognized). *)
let is_const_function (fundec: fundec): bool =
  let ownvids =
    List.map (fun (v: varinfo) -> v.vid)
      (fundec.sdecls#get_formals @ fundec.sdecls#get_locals) in
  let rec exp_ok (e: exp) =
    match e with
    | Const _ | SizeOf _ | SizeOfStr _ | AlignOf _ | AddrOfLabel _ -> true
    | SizeOfE _ | AlignOfE _ -> true      (* not evaluated (C11 6.5.3.4p2) *)
    | Lval lv -> lval_ok lv
    | UnOp (_, e1, _) | CastE (_, e1) -> exp_ok e1
    | BinOp (_, e1, e2, _) -> exp_ok e1 && exp_ok e2
    | Question (e1, e2, e3, _) -> exp_ok e1 && exp_ok e2 && exp_ok e3
    | AddrOf _ | StartOf _ -> false
    | FnApp _ | CnApp _ -> false
  and lval_ok ((host, off): lval) =
    (match host with
     | Var (_, vid) -> List.mem vid ownvids
     | Mem _ -> false) && offset_ok off
  and offset_ok (off: offset) =
    match off with
    | NoOffset -> true
    | Field (_, o) -> offset_ok o
    | Index (e, o) -> exp_ok e && offset_ok o in
  let instr_ok (i: instr) =
    match i with
    | Set (lv, e, _) -> lval_ok lv && exp_ok e
    | VarDecl _ -> true
    | Call _ | Asm _ -> false in
  let rec block_ok (b: block) = List.for_all stmt_ok b.bstmts
  and stmt_ok (s: stmt) =
    match s.skind with
    | Instr l -> List.for_all instr_ok l
    | Return (Some e, _) -> exp_ok e
    | Return (None, _) | Goto _ | Break _ | Continue _ -> true
    | ComputedGoto (e, _) -> exp_ok e
    | If (e, b1, b2, _) -> exp_ok e && block_ok b1 && block_ok b2
    | Switch (e, b, _, _) -> exp_ok e && block_ok b
    | Loop (b, _, _, _) | Block b -> block_ok b
    | TryFinally _ | TryExcept _ -> false in
  is_write_free fundec && block_ok fundec.sbody


(* XFunctional (modifies nothing) for a write-free function that is not
   exported (its callers use its declared side effects). *)
let record_functional_guarantee (fundec: fundec) =
  let fname = fundec.svar.vname in
  if file_contract#is_exported_function fname then
    ()
  else if is_write_free fundec then
    let fApi = proof_scaffolding#get_function_api fname in
    begin
      log_diagnostics_result
        ~tag:"record_functional_guarantee"
        ~msg:fname
        __FILE__ __LINE__
        ["write-free: functional"];
      fApi#add_sideeffect_guarantee XFunctional;
      (if is_const_function fundec then
         begin
           log_diagnostics_result
             ~tag:"record_functional_guarantee"
             ~msg:fname
             __FILE__ __LINE__
             ["result depends on the arguments only: const-function"];
           fApi#add_sideeffect_guarantee XConstFunction
         end)
    end
  else
    ()


(* formals (vids) of a function that keep their initial value throughout:
   not assigned (Set, the result of a call, asm output) and whose address is
   not taken *)
let unmodified_formals_table: (string, int list) Hashtbl.t = Hashtbl.create 3


let unmodified_formals (fundec: fundec): int list =
  let assigned = ref [] in
  let lhs ((host, _): lval) =
    match host with
    | Var (_, vid) -> assigned := vid :: !assigned
    | Mem _ -> () in
  let instr (i: instr) =
    match i with
    | Set (lv, _, _) -> lhs lv
    | Call (Some lv, _, _, _) -> lhs lv
    | Call (None, _, _, _) | VarDecl _ -> ()
    | Asm (_, _, outputs, _, _, _) -> List.iter (fun (_, _, lv) -> lhs lv) outputs in
  let rec block (b: block) = List.iter stmt b.bstmts
  and stmt (s: stmt) =
    match s.skind with
    | Instr l -> List.iter instr l
    | If (_, b1, b2, _) -> (block b1; block b2)
    | Switch (_, b, _, _) | Loop (b, _, _, _) | Block b -> block b
    | TryFinally (b1, b2, _) -> (block b1; block b2)
    | TryExcept (b1, (il, _), b2, _) -> (block b1; List.iter instr il; block b2)
    | Return _ | Goto _ | ComputedGoto _ | Break _ | Continue _ -> () in
  let _ = block fundec.sbody in
  List.filter_map (fun (v: varinfo) ->
      if v.vaddrof || List.mem v.vid !assigned then None else Some v.vid)
    fundec.sdecls#get_formals


let record_unmodified_formals (fundec: fundec) =
  Hashtbl.replace
    unmodified_formals_table fundec.svar.vname (unmodified_formals fundec)


let is_unmodified_formal (fname: string) (vid: int): bool =
  match Hashtbl.find_opt unmodified_formals_table fname with
  | Some l -> List.mem vid l
  | None -> false
