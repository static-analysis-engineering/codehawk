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

(* Tests for the captures(i, C) side effect (analyzer issue #79) in
   CCHExternalPredicate and the summary reader: the xml representation, the
   well-formedness check (a captures(i, none) that contradicts a
   postcondition on the return value), and the captures declared in the
   library summaries (cchsummaries, a dependency of this test). *)

(* chutil *)
open CHPrettyUtil
open CHLogger
open CHXmlDocument
open CHXmlReader

(* cchlib *)
open CCHBasicTypes
open CCHExternalPredicate
open CCHFunctionSummary
open CCHLibTypes

module A = TCHAssertion
module TS = TCHTestSuite


let testname = "cCHExternalPredicateTest"
let lastupdated = "2026-11-28"


let arg (i: int) = ArgValue (ParFormal i, ArgNoOffset)
let x2s (p: xpredicate_t) = pretty_to_string (xpredicate_to_pretty p)
let bool_str b = if b then "true" else "false"

let params = [("s1", 1); ("s2", 2); ("n", 3)]


let test_relations () =
  begin
    TS.new_testsuite (testname ^ "-relations") lastupdated;

    TS.add_simple_test
      ~title:"return-eq-arg"
      (fun () ->
        let p = XRelationalExpr (Eq, ReturnValue, arg 1) in
        begin
          A.equal_string ~msg:"arg 1" "true"
            (bool_str (xpredicate_relates_return_to_arg 1 p));
          A.equal_string ~msg:"arg 2" "false"
            (bool_str (xpredicate_relates_return_to_arg 2 p))
        end);

    TS.add_simple_test
      ~title:"return-ge-arg-strchr"
      (fun () ->
        A.equal_string "true"
          (bool_str
             (xpredicate_relates_return_to_arg 1
                (XRelationalExpr (Ge, ReturnValue, arg 1)))));

    TS.add_simple_test
      ~title:"region-eq"
      (fun () ->
        A.equal_string "true"
          (bool_str
             (xpredicate_relates_return_to_arg 1
                (XRelationalExpr (Eq, Region ReturnValue, Region (arg 1))))));

    TS.add_simple_test
      ~title:"offset-arg"
      (fun () ->
        A.equal_string "true"
          (bool_str
             (xpredicate_relates_return_to_arg 1
                (XRelationalExpr
                   (Eq, ReturnValue, ArithmeticExpr (PlusPI, arg 1, arg 3))))));

    TS.add_simple_test
      ~title:"ne-not-related"
      (fun () ->
        A.equal_string "false"
          (bool_str
             (xpredicate_relates_return_to_arg 1
                (XRelationalExpr (Ne, ReturnValue, arg 1)))));

    TS.add_simple_test
      ~title:"addressed-value-not-related"
      (fun () ->
        A.equal_string "false"
          (bool_str
             (xpredicate_relates_return_to_arg 1
                (XRelationalExpr
                   (Eq, ReturnValue, ArgAddressedValue (arg 1, ArgNoOffset))))));

    TS.add_simple_test
      ~title:"conflicts"
      (fun () ->
        let posts = [XRelationalExpr (Eq, ReturnValue, arg 1)] in
        let sides =
          [XCaptures (arg 1, CapNone); XCaptures (arg 2, CapNone);
           XCaptures (arg 1, CapReturn)] in
        A.equal_string "captures(s1, none)"
          (String.concat ";"
             (List.map (fun p ->
                  match p with
                  | XCaptures (ArgValue (ParFormal 1, _), CapNone) ->
                     "captures(s1, none)"
                  | _ -> x2s p) (captures_declaration_conflicts posts sides))));

    TS.launch_tests ()
  end


let summary_xml (name: string) (post: string) (side: string) =
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>"
  ^ "<codehawk-summary-file><function-summary name=\"" ^ name ^ "\">"
  ^ "<parameters><par name=\"s1\" nr=\"1\"/><par name=\"s2\" nr=\"2\"/>"
  ^ "</parameters><preconditions/><postconditions>" ^ post
  ^ "</postconditions><sideeffects>" ^ side ^ "</sideeffects>"
  ^ "</function-summary></codehawk-summary-file>"

let captures_xml (channels: string) (par: string) =
  "<sideeffect><math><apply><captures channels=\"" ^ channels ^ "\"/><ci>"
  ^ par ^ "</ci></apply></math></sideeffect>"

let return_eq_s1 =
  "<post><math><apply><eq/><return/><ci>s1</ci></apply></math></post>"

let captures_of (fs: function_summary_t) =
  String.concat ";"
    (List.filter_map (fun (p, _) ->
         match p with
         | XCaptures (ArgValue (ParFormal i, ArgNoOffset), c) ->
            Some ((string_of_int i) ^ ":"
                  ^ CCHSumTypeSerializer.capture_channels_mfts#ts c)
         | _ -> None) fs.fs_sideeffects)


let test_xml () =
  begin
    TS.new_testsuite (testname ^ "-xml") lastupdated;

    TS.add_simple_test
      ~title:"roundtrip"
      (fun () ->
        List.iter (fun c ->
            let p = XCaptures (arg 2, c) in
            let node = xmlElement "sideeffect" in
            let _ = write_xmlx_xpredicate node params p in
            let doc =
              readXmlDocumentString
                ("<x>" ^ (pretty_to_string node#toPretty) ^ "</x>") in
            let rnode =
              (doc#getRoot#getTaggedChild "sideeffect")#getTaggedChild "math" in
            A.equal_string ~msg:(x2s p) (x2s p)
              (String.concat ";"
                 (List.map x2s (read_xml_xpredicate rnode params))))
          [CapNone; CapReturn; CapAll]);

    TS.add_simple_test
      ~title:"summary-captures"
      (fun () ->
        let _ =
          function_summary_library#read_function_summary_string "tst_cap"
            (summary_xml "tst_cap" return_eq_s1
               ((captures_xml "ret" "s1") ^ (captures_xml "none" "s2"))) in
        A.equal_string "1:ret;2:none"
          (captures_of (function_summary_library#get_summary "tst_cap")));

    TS.add_simple_test
      ~title:"summary-conflict-weakened"
      (fun () ->
        let errors = ch_error_log#tagsize "summary well-formedness" in
        let _ =
          function_summary_library#read_function_summary_string "tst_conflict"
            (summary_xml "tst_conflict" return_eq_s1
               ((captures_xml "none" "s1") ^ (captures_xml "none" "s2"))) in
        begin
          A.equal_string ~msg:"weakened" "1:ret;2:none"
            (captures_of (function_summary_library#get_summary "tst_conflict"));
          A.equal_string ~msg:"reported" "1"
            (string_of_int
               ((ch_error_log#tagsize "summary well-formedness") - errors))
        end);

    TS.launch_tests ()
  end


(* the summaries in the source tree (deps in dune) *)
let summarydir = "../../../../CHC/cchsummaries"

let read_file (path: string) =
  let ch = open_in_bin path in
  let s = really_input_string ch (in_channel_length ch) in
  begin close_in ch; s end

let summary_files () =
  let dirs =
    List.filter (fun d -> Sys.is_directory (Filename.concat summarydir d))
      (Array.to_list (Sys.readdir summarydir)) in
  List.concat_map (fun d ->
      let dir = Filename.concat summarydir d in
      List.filter_map (fun f ->
          if Filename.check_suffix f ".xml" then
            Some (Filename.concat d f)
          else
            None) (Array.to_list (Sys.readdir dir))) dirs


let test_library_summaries () =
  begin
    TS.new_testsuite (testname ^ "-library") lastupdated;

    (* every summary with captures is well-formed: no captures(i, none) that
       contradicts a postcondition on the return value *)
    TS.add_simple_test
      ~title:"wellformed"
      (fun () ->
        let files = summary_files () in
        let errors = ch_error_log#tagsize "summary well-formedness" in
        let ncaptures = ref 0 in
        begin
          List.iter (fun f ->
              let name = "lib:" ^ f in
              try
                begin
                  function_summary_library#read_function_summary_string
                    name (read_file (Filename.concat summarydir f));
                  (if captures_of (function_summary_library#get_summary name)
                      <> "" then incr ncaptures)
                end
              with _ -> ()) files;
          A.equal_string ~msg:"well-formedness errors" "0"
            (string_of_int
               ((ch_error_log#tagsize "summary well-formedness") - errors));
          A.equal_string ~msg:"summaries with captures" "true"
            (bool_str (!ncaptures >= 50))
        end);

    TS.add_simple_test
      ~title:"memcpy-strchr-strlen"
      (fun () ->
        let get f =
          let name = "lib:" ^ f in
          begin
            function_summary_library#read_function_summary_string
              name (read_file (Filename.concat summarydir f));
            captures_of (function_summary_library#get_summary name)
          end in
        begin
          A.equal_string ~msg:"memcpy" "1:ret;2:none" (get "string/memcpy.xml");
          A.equal_string ~msg:"strchr" "1:ret" (get "string/strchr.xml");
          A.equal_string ~msg:"strlen" "1:none" (get "string/strlen.xml");
          A.equal_string ~msg:"strtol" "1:all;2:none" (get "stdlib/strtol.xml")
        end);

    TS.launch_tests ()
  end


(* Conditional predicates: XConditional (guard, p), xml implies; the guard is
   evaluated syntactically on the call arguments. *)

let math_xml (app: string) = "<x><math>" ^ app ^ "</math></x>"

let read_math (xml: string) =
  let doc = readXmlDocumentString xml in
  read_xml_xpredicate (doc#getRoot#getTaggedChild "math") params

let notnull_s1 = "<apply><not-null/><ci>s1</ci></apply>"

let nullptr = CastE (TPtr (TVoid [], []), Const (CInt (0L, IInt, None)))
let ptrvar = Lval (Var ("p", 7), NoOffset)
let addrof = AddrOf (Var ("x", 8), NoOffset)
let strlit = Const (CStr "abc")

let opt_str (b: bool option) =
  match b with Some true -> "true" | Some false -> "false" | None -> "unknown"

let recvfrom_conditionals (fs: function_summary_t) =
  let count l =
    List.length
      (List.filter (fun (p, _) ->
           match p with XConditional _ -> true | _ -> false) l) in
  (count fs.fs_preconditions, count fs.fs_postconditions)


let test_conditional () =
  begin
    TS.new_testsuite (testname ^ "-conditional") "2026-12-03";

    TS.add_simple_test
      ~title:"roundtrip"
      (fun () ->
        let p =
          XConditional
            (XNotNull (arg 1),
             XInitialized (ArgAddressedValue (arg 2, ArgNoOffset))) in
        let node = xmlElement "post" in
        let _ = write_xmlx_xpredicate node params p in
        let doc =
          readXmlDocumentString
            ("<x>" ^ (pretty_to_string node#toPretty) ^ "</x>") in
        let rnode = (doc#getRoot#getTaggedChild "post")#getTaggedChild "math" in
        A.equal_string (x2s p)
          (String.concat ";" (List.map x2s (read_xml_xpredicate rnode params))));

    TS.add_simple_test
      ~title:"implies-deref-read"
      (fun () ->
        (* deref-read is initialized-range and not-null: two conditionals *)
        let ps =
          read_math
            (math_xml
               ("<apply><implies/>" ^ notnull_s1
                ^ "<apply><deref-read/><ci>s2</ci>"
                ^ "<apply><index-size/><cn>1</cn></apply></apply></apply>")) in
        A.equal_string "2"
          (string_of_int
             (List.length
                (List.filter (fun p ->
                     match p with
                     | XConditional (XNotNull (ArgValue (ParFormal 1, _)), _) -> true
                     | _ -> false) ps))));

    TS.add_simple_test
      ~title:"guard-rejected"
      (fun () ->
        let r =
          try
            let _ =
              read_math
                (math_xml
                   ("<apply><implies/>"
                    ^ "<apply><initialized/><ci>s1</ci></apply>"
                    ^ "<apply><not-null/><ci>s2</ci></apply></apply>")) in
            "accepted"
          with _ -> "rejected" in
        A.equal_string "rejected" r);

    TS.add_simple_test
      ~title:"eval-guard"
      (fun () ->
        let g n = XNotNull (arg n) and gn n = XNull (arg n) in
        let args = [nullptr; ptrvar; addrof; strlit] in
        begin
          A.equal_string
            ~msg:"not-null(NULL)" "false" (opt_str (eval_xguard (g 1) args));
          A.equal_string
            ~msg:"null(NULL)" "true" (opt_str (eval_xguard (gn 1) args));
          A.equal_string
            ~msg:"not-null(p)" "unknown" (opt_str (eval_xguard (g 2) args));
          A.equal_string
            ~msg:"not-null(&x)" "true" (opt_str (eval_xguard (g 3) args));
          A.equal_string
            ~msg:"not-null(str)" "true" (opt_str (eval_xguard (g 4) args));
          A.equal_string
            ~msg:"out of range" "unknown" (opt_str (eval_xguard (g 5) args))
        end);

    TS.add_simple_test
      ~title:"resolve"
      (fun () ->
        let post = XInitialized (ArgAddressedValue (arg 2, ArgNoOffset)) in
        let ps = [XConditional (XNotNull (arg 1), post); XNotNull ReturnValue] in
        begin
          A.equal_string ~msg:"guard true" "2"
            (string_of_int
               (List.length (resolve_xconditionals [addrof; addrof] ps)));
          A.equal_string ~msg:"guard false" "1"
            (string_of_int
               (List.length (resolve_xconditionals [nullptr; addrof] ps)));
          A.equal_string ~msg:"guard unknown" "1"
            (string_of_int
               (List.length (resolve_xconditionals [ptrvar; addrof] ps)))
        end);

    TS.add_simple_test
      ~title:"relates-under-guard"
      (fun () ->
        A.equal_string "true"
          (bool_str
             (xpredicate_relates_return_to_arg 2
                (XConditional
                   (XNotNull (arg 1), XRelationalExpr (Eq, ReturnValue, arg 2))))));

    TS.add_simple_test
      ~title:"recvfrom-summary"
      (fun () ->
        let name = "lib:socket/recvfrom.xml" in
        begin
          function_summary_library#read_function_summary_string
            name (read_file (Filename.concat summarydir "socket/recvfrom.xml"));
          let (npre, npost) =
            recvfrom_conditionals (function_summary_library#get_summary name) in
          A.equal_string "3,1"
            ((string_of_int npre) ^ "," ^ (string_of_int npost))
        end);

    TS.launch_tests ()
  end


let () =
  begin
    TS.new_testfile testname lastupdated;
    test_relations ();
    test_xml ();
    test_library_summaries ();
    test_conditional ();
    TS.exit_file ()
  end
