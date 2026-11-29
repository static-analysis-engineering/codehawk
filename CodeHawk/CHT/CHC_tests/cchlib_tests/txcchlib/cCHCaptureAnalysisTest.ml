(* =============================================================================
   CodeHawk Unit Testing Framework
   Author: Henny Sipma
   Adapted from: Kaputt (https://kaputt.x9c.fr/index.html)
   ------------------------------------------------------------------------------
   The MIT License (MIT)

   Copyright (c) 2026      Aarno Labs LLC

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


(* Tests for CCHCaptureAnalysis (analyzer issue #79, design captures(i, C)):
   the closure of copies of a seed (parameter value or address of a local)
   and the classification of sinks, on hand-built CIL bodies.

   Variables (vid): p 1 (pointer parameter, the seed in most tests), q 2,
   r 8 (pointer locals), x 3, n 5 (int locals), s 4 (local struct), b 6
   (local array), g 100 (global). Trackable: 1, 2, 3, 5, 8. *)

(* cchlib *)
open CCHBasicTypes
open CCHCaptureAnalysis

module A = TCHAssertion
module TS = TCHTestSuite


let testname = "cCHCaptureAnalysisTest"
let lastupdated = "2026-11-27"


let loc = {line = 1; file = "t.c"; byte = 0}
let intt = TInt (IInt, [])
let ptrt = TPtr (intt, [])
let ulongt = TInt (IULong, [])
let boolt = TInt (IBool, [])

let var (name: string) (vid: int): lval = (Var (name, vid), NoOffset)
let v (name: string) (vid: int): exp = Lval (var name vid)
let p = v "p" 1
let q = v "q" 2
let r = v "r" 8
let x = v "x" 3
let zero = Const (CInt (0L, IInt, None))
let one = Const (CInt (1L, IInt, None))
let fn (name: string) = v name 200

let stmt (k: stmtkind): stmt =
  {labels = []; skind = k; sid = 0; succs = []; preds = []}
let set (lv: lval) (e: exp) = stmt (Instr [Set (lv, e, loc)])
let call (lvo: lval option) (f: exp) (args: exp list) =
  stmt (Instr [Call (lvo, f, args, loc)])
let ret (e: exp) = stmt (Return (Some e, loc))
let blk (l: stmt list): block = {battrs = []; bstmts = l}

let trackable (vid: int) = List.mem vid [1; 2; 3; 5; 8]

let run ?(result_may_carry = fun (_: exp) (_: int) -> true)
      ?(is_pointer_exp = fun (_: exp) -> false)
      (seed: capture_seed_t) (l: stmt list) =
  analyze_block_captures
    ~unroll:(fun t -> t) ~is_pointer_exp ~trackable ~result_may_carry seed (blk l)

(* pointer-typed expressions in the tests *)
let is_ptr (e: exp) =
  match e with
  | Lval (Var (_, (1 | 2 | 8)), NoOffset) -> true
  | CastE (TPtr _, _) -> true
  | _ -> false

(* printers independent of the implementation *)
let kind_str (k: capture_sink_kind_t) =
  match k with
  | CSStore ((Var (name, _), _)) -> "store:" ^ name
  | CSStore ((Mem _, _)) -> "store:mem"
  | CSReturn -> "return"
  | CSCallArgument (Lval (Var (f, _), NoOffset), j) ->
     "arg:" ^ f ^ ":" ^ (string_of_int j)
  | CSCallArgument (_, j) -> "arg:?:" ^ (string_of_int j)
  | CSIntegerConversion _ -> "intconv"
  | CSAddressOfCopy vid -> "addrof:" ^ (string_of_int vid)
  | CSAsmOperand -> "asm"
  | CSStoreResult ((Var (name, _), _), _, j) ->
     "result:" ^ name ^ ":" ^ (string_of_int j)
  | CSStoreResult (_, _, j) -> "result:mem:" ^ (string_of_int j)

let sinks (res: capture_analysis_int) =
  String.concat "," (List.map (fun s -> kind_str s.cs_kind) res#sinks)

let copies (res: capture_analysis_int) =
  String.concat "," (List.map string_of_int res#copies)

let check ?(msg = "") (expected: string) (res: capture_analysis_int) =
  A.equal_string ~msg:(msg ^ " sinks") expected (sinks res)

let seed = CSeedParameter 1


let test_parameter_seed () =
  begin
    TS.new_testsuite (testname ^ "-parameter") lastupdated;

    TS.add_simple_test
      ~title:"store-global"
      (fun () -> check "store:g" (run seed [set (var "g" 100) p]));

    TS.add_simple_test
      ~title:"copy-then-store"
      (fun () ->
        let res = run seed [set (var "q" 2) p; set (var "g" 100) q] in
        begin
          A.equal_string ~msg:"copies" "1,2" (copies res);
          check "store:g" res
        end);

    (* flow-insensitive: the copy is found even if the use precedes the
       assignment in program order (loops) *)
    TS.add_simple_test
      ~title:"copy-order-independent"
      (fun () ->
        check "store:g" (run seed [set (var "g" 100) q; set (var "q" 2) p]));

    TS.add_simple_test
      ~title:"return-arithmetic"
      (fun () ->
        check "return" (run seed [ret (BinOp (PlusPI, p, one, ptrt))]));

    TS.add_simple_test
      ~title:"no-sinks-dereference-comparison"
      (fun () ->
        check "" (run seed [
                      set (Mem p, NoOffset) one;
                      set (var "x" 3) (Lval (Mem p, NoOffset));
                      set (var "g" 100) (Lval (Mem p, NoOffset));
                      stmt (If (BinOp (Eq, p, zero, intt), blk [], blk [], loc));
                      set (var "n" 5) (BinOp (MinusPP, p, q, intt));
                      ret (UnOp (LNot, p, intt))]));

    TS.add_simple_test
      ~title:"field-address-and-array-decay"
      (fun () ->
        check "store:g,store:g"
          (run seed [
               set (var "g" 100) (AddrOf (Mem p, Field (("f", 1), NoOffset)));
               set (var "g" 100)
                 (StartOf (Mem p, Field (("arr", 1), NoOffset)))]));

    TS.add_simple_test
      ~title:"integer-conversion"
      (fun () ->
        let res = run seed [set (var "n" 5) (CastE (ulongt, p))] in
        begin
          A.equal_string ~msg:"copies" "1" (copies res);
          check "intconv" res
        end);

    TS.add_simple_test
      ~title:"benign-conversions"
      (fun () ->
        check "" (run seed [
                      set (var "x" 3) (CastE (boolt, p));
                      stmt (If (CastE (boolt, p), blk [], blk [], loc));
                      set (var "q" 2) (CastE (TPtr (TVoid [], []), p))]));

    TS.add_simple_test
      ~title:"conversion-in-condition"
      (fun () ->
        check "intconv"
          (run seed [stmt (If (BinOp (Gt, CastE (ulongt, p), one, intt),
                                blk [], blk [], loc))]));

    (* CIL translates p == 0 into (unsigned long)p == (unsigned long)(int * )0 *)
    TS.add_simple_test
      ~title:"cil-pointer-comparison-not-sink"
      (fun () ->
        check "" (run ~is_pointer_exp:is_ptr seed [
                      stmt (If (BinOp (Eq, CastE (ulongt, p),
                                       CastE (ulongt, CastE (ptrt, zero)), intt),
                                blk [], blk [], loc));
                      set (var "x" 3)
                        (BinOp (Lt, CastE (ulongt, p), CastE (ulongt, q), intt))]));

    TS.add_simple_test
      ~title:"integer-comparison-is-sink"
      (fun () ->
        let cmpint = stmt (If (BinOp (Eq, CastE (ulongt, p), one, intt),
                               blk [], blk [], loc)) in
        let cmpptr = stmt (If (BinOp (Eq, CastE (ulongt, p),
                                      CastE (ulongt, CastE (ptrt, zero)), intt),
                               blk [], blk [], loc)) in
        begin
          (* a converted pointer compared with an integer is an exposure *)
          check ~msg:"with types" "intconv"
            (run ~is_pointer_exp:is_ptr seed [cmpint; cmpptr]);
          (* without type information no comparison is exempt *)
          check ~msg:"without types" "intconv,intconv" (run seed [cmpint; cmpptr])
        end);

    TS.add_simple_test
      ~title:"call-argument"
      (fun () -> check "arg:f:1" (run seed [call None (fn "f") [p; one]]));

    TS.add_simple_test
      ~title:"call-result-carries"
      (fun () ->
        check "arg:f:1,store:g"
          (run seed [call (Some (var "q" 2)) (fn "f") [p];
                     set (var "g" 100) q]));

    TS.add_simple_test
      ~title:"call-result-does-not-carry"
      (fun () ->
        check "arg:f:1"
          (run ~result_may_carry:(fun _ _ -> false) seed
             [call (Some (var "q" 2)) (fn "f") [p];
              set (var "g" 100) q]));

    TS.add_simple_test
      ~title:"call-result-stored-globally"
      (fun () ->
        check "arg:f:1,result:g:1"
          (run seed [call (Some (var "g" 100)) (fn "f") [p]]));

    TS.add_simple_test
      ~title:"address-of-copy"
      (fun () ->
        check "addrof:1"
          (run seed [call None (fn "memcpy")
                       [StartOf (var "b" 6); AddrOf (var "p" 1); one]]));

    (* q is address-taken, hence not a copy: the assignment is a store *)
    TS.add_simple_test
      ~title:"address-taken-local-not-tracked"
      (fun () ->
        let res = run seed [set (var "q" 2) p; set (var "r" 8) (AddrOf (var "q" 2))] in
        begin
          A.equal_string ~msg:"copies" "1" (copies res);
          check "store:q" res
        end);

    TS.add_simple_test
      ~title:"local-aggregate"
      (fun () ->
        check "store:s,store:b"
          (run seed [
               set (Var ("s", 4), Field (("f", 2), NoOffset)) p;
               set (Var ("b", 6), Index (zero, NoOffset)) p]));

    TS.add_simple_test
      ~title:"store-into-pointee"
      (fun () -> check "store:mem" (run seed [set (Mem q, NoOffset) p]));

    TS.add_simple_test
      ~title:"question"
      (fun () ->
        check "store:g"
          (run seed [set (var "g" 100) (Question (x, p, zero, ptrt))]));

    TS.add_simple_test
      ~title:"asm-input"
      (fun () ->
        check "asm"
          (run seed [stmt (Instr [Asm ([], [], [], [(None, "r", p)], [], loc)])]));

    TS.add_simple_test
      ~title:"nested-blocks"
      (fun () ->
        check "store:g,return"
          (run seed [
               stmt (Loop (blk [
                               stmt (If (x, blk [set (var "g" 100) p],
                                         blk [], loc))], loc, None, None));
               stmt (Block (blk [ret r]));
               set (var "r" 8) q;
               set (var "q" 2) p]));

    TS.launch_tests ()
  end


let test_address_seed () =
  let aseed = CSeedAddress 3 in
  begin
    TS.new_testsuite (testname ^ "-address") lastupdated;

    TS.add_simple_test
      ~title:"copy-call-store"
      (fun () ->
        let res = run aseed [
                      set (var "q" 2) (AddrOf (var "x" 3));
                      call None (fn "f") [q];
                      set (var "g" 100) (AddrOf (var "x" 3))] in
        begin
          A.equal_string ~msg:"copies" "2" (copies res);
          check "arg:f:1,store:g" res
        end);

    TS.add_simple_test
      ~title:"value-and-dereference-not-sinks"
      (fun () ->
        check "" (run aseed [
                      set (var "x" 3) one;
                      call None (fn "f") [x];
                      set (Mem (AddrOf (var "x" 3)), NoOffset) one;
                      set (var "g" 100) x]));

    TS.add_simple_test
      ~title:"aggregate-rule"
      (fun () ->
        check "store:s"
          (run aseed [set (Var ("s", 4), Field (("next", 3), NoOffset))
                        (AddrOf (var "x" 3))]));

    TS.add_simple_test
      ~title:"other-address-not-derived"
      (fun () ->
        check "" (run aseed [set (var "g" 100) (AddrOf (var "n" 5))]));

    TS.launch_tests ()
  end


(* the classification methods used by proof-obligation creation *)
let test_classification () =
  let b (v: bool) = string_of_bool v in
  let res = run seed [set (var "q" 2) p; set (var "r" 8) (AddrOf (var "n" 5))] in
  begin
    TS.new_testsuite (testname ^ "-classification") lastupdated;

    TS.add_simple_test
      ~title:"store-is-sink"
      (fun () ->
        begin
          A.equal_string ~msg:"trackable copy" "false" (b (res#store_is_sink (var "q" 2)));
          A.equal_string ~msg:"global" "true" (b (res#store_is_sink (var "g" 100)));
          A.equal_string ~msg:"address-taken local" "true"
            (b (res#store_is_sink (var "n" 5)));
          A.equal_string ~msg:"field of local" "true"
            (b (res#store_is_sink (Var ("s", 4), Field (("f", 2), NoOffset))));
          A.equal_string ~msg:"memory" "true" (b (res#store_is_sink (Mem q, NoOffset)))
        end);

    TS.add_simple_test
      ~title:"derived"
      (fun () ->
        begin
          A.equal_string ~msg:"copy" "true" (b (res#derived q));
          A.equal_string ~msg:"load" "false" (b (res#derived (Lval (Mem q, NoOffset))));
          A.equal_string ~msg:"non-copy" "false" (b (res#derived r));
          A.equal_string ~msg:"is_copy" "true" (b (res#is_copy 2))
        end);

    TS.add_simple_test
      ~title:"conversion-and-address"
      (fun () ->
        begin
          A.equal_string ~msg:"int cast" "true" (b (res#conversion_is_sink ulongt q));
          A.equal_string ~msg:"bool cast" "false" (b (res#conversion_is_sink boolt q));
          A.equal_string ~msg:"ptr cast" "false" (b (res#conversion_is_sink ptrt q));
          A.equal_string ~msg:"int cast non-derived" "false"
            (b (res#conversion_is_sink ulongt r));
          A.equal_string ~msg:"&q" "true" (b (res#address_of_is_sink (var "q" 2)));
          A.equal_string ~msg:"&n" "false" (b (res#address_of_is_sink (var "n" 5)))
        end);

    TS.add_simple_test
      ~title:"call-result-sink"
      (fun () ->
        let jstr o = match o with Some (j, _) -> string_of_int j | None -> "none" in
        begin
          A.equal_string ~msg:"global lhs" "2"
            (jstr (res#call_result_sink (var "g" 100) (fn "f") [one; q]));
          A.equal_string ~msg:"trackable lhs" "none"
            (jstr (res#call_result_sink (var "q" 2) (fn "f") [q]));
          A.equal_string ~msg:"no derived argument" "none"
            (jstr (res#call_result_sink (var "g" 100) (fn "f") [r]))
        end);

    TS.launch_tests ()
  end


let () =
  begin
    TS.new_testfile testname lastupdated;
    test_parameter_seed ();
    test_address_seed ();
    test_classification ();
    TS.exit_file ()
  end
