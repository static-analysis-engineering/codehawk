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

(* cchlib *)
open CCHBasicTypes

module H = Hashtbl


(* formals (vids) of a function that keep their initial value throughout:
   not assigned (Set, the result of a call, asm output) and whose address is
   not taken *)
let unmodified_formals_table: (string, int list) H.t = H.create 3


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
  H.replace
    unmodified_formals_table fundec.svar.vname (unmodified_formals fundec)


let is_unmodified_formal (fname: string) (vid: int): bool =
  match H.find_opt unmodified_formals_table fname with
  | Some l -> List.mem vid l
  | None -> false
