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


(* Tests for CCHXPredicateCategory (analyzer issue #78): the category of each
   external predicate, the sections in which it is allowed, and the
   predicates of the library summaries (cchsummaries, a dependency of this
   test) that are in the wrong section. *)

(* cchlib *)
open CCHExternalPredicate
open CCHFunctionSummary
open CCHLibTypes
open CCHXPredicateCategory

module A = TCHAssertion
module TS = TCHTestSuite


let testname = "cCHXPredicateCategoryTest"
let lastupdated = "2026-11-30"


let arg (i: int) = ArgValue (ParFormal i, ArgNoOffset)
let cat (p: xpredicate_t) = xpredicate_category_to_string (xpredicate_category p)
let bool_str b = if b then "true" else "false"


let test_categories () =
  begin
    TS.new_testsuite (testname ^ "-categories") lastupdated;

    TS.add_simple_test
      ~title:"state"
      (fun () ->
        List.iter (fun p -> A.equal_string ~msg:(xpredicate_tag p) "state" (cat p))
          [XNotNull (arg 1); XBuffer (arg 1, arg 2); XInitialized (arg 1);
           XInitializedRange (arg 1, arg 2); XAllocationBase ReturnValue;
           XNullTerminated (arg 1); XValidMem (arg 1);
           XRelationalExpr (Ge, ReturnValue, NumConstant CHNumerical.numerical_zero)]);

    TS.add_simple_test
      ~title:"pre-post-only"
      (fun () ->
        begin
          List.iter (fun p ->
              A.equal_string ~msg:(xpredicate_tag p) "precondition" (cat p))
            [XOutputFormatString (arg 1); XInputFormatString (arg 1);
             XControlledResource ("r", arg 1)];
          List.iter (fun p ->
              A.equal_string ~msg:(xpredicate_tag p) "postcondition" (cat p))
            [XFalse; XNewMemory ReturnValue;
             XPreservesValue (ArgValue (ParGlobal "g", ArgNoOffset));
             XTainted (ReturnValue, None, None)]
        end);

    (* decisions 2026-11-30: preserves-null-termination and formatted-input
       are memory effects; captures is an observable effect; writes-errno is
       exempt *)
    TS.add_simple_test
      ~title:"side-effects"
      (fun () ->
        begin
          List.iter (fun p ->
              A.equal_string ~msg:(xpredicate_tag p) "memory-effect" (cat p))
            [XBlockWrite (arg 1, arg 2); XConstTerm (arg 1); XFunctional;
             XPreservesAllMemory; XPreservesAllMemoryX [arg 1];
             XPreservesMemory (arg 1); XPreservesNullTermination;
             XFormattedInput (arg 2); XFreed (arg 1); XInvalidated (arg 1)];
          List.iter (fun p ->
              A.equal_string ~msg:(xpredicate_tag p) "observable-effect" (cat p))
            [XCaptures (arg 1, CapNone);
             XPolicyTransition (arg 1, "p", "t")];
          A.equal_string ~msg:"writes-errno" "exempt" (cat XWritesErrno)
        end);

    TS.add_simple_test
      ~title:"sections"
      (fun () ->
        let allowed sec p = bool_str (is_allowed_in_section sec p) in
        begin
          A.equal_string ~msg:"not-null pre" "true"
            (allowed SecPrecondition (XNotNull (arg 1)));
          A.equal_string ~msg:"not-null error-post" "true"
            (allowed SecErrorPostcondition (XNotNull (arg 1)));
          A.equal_string ~msg:"initialized side" "false"
            (allowed SecSideEffect (XInitialized (arg 1)));
          A.equal_string ~msg:"preserves-all-memory post" "false"
            (allowed SecPostcondition XPreservesAllMemory);
          A.equal_string ~msg:"preserves-all-memory side" "true"
            (allowed SecSideEffect XPreservesAllMemory);
          A.equal_string ~msg:"format pre" "true"
            (allowed SecPrecondition (XOutputFormatString (arg 1)));
          A.equal_string ~msg:"format post" "false"
            (allowed SecPostcondition (XOutputFormatString (arg 1)));
          A.equal_string ~msg:"false pre" "false" (allowed SecPrecondition XFalse);
          A.equal_string ~msg:"captures post" "false"
            (allowed SecPostcondition (XCaptures (arg 1, CapAll)));
          A.equal_string ~msg:"writes-errno post" "true"
            (allowed SecPostcondition XWritesErrno);
          A.equal_string ~msg:"writes-errno side" "true"
            (allowed SecSideEffect XWritesErrno);
          A.equal_string ~msg:"misplaced" "1"
            (string_of_int
               (List.length
                  (misplaced_predicates
                     [(SecPostcondition, [XNotNull ReturnValue; XFunctional]);
                      (SecSideEffect, [XFunctional])])))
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


(* The misplaced predicates of the library summaries, as
   file:section:predicate. Migration step 2 of #78 (2026-11-30) moved the 20
   initialized / initialized-range / allocation-base entries from the side
   effects to the postconditions. *)
let expected_misplaced: string list = []


let test_library_summaries () =
  begin
    TS.new_testsuite (testname ^ "-library") lastupdated;

    TS.add_simple_test
      ~title:"misplaced"
      (fun () ->
        let unreadable = ref [] in
        let found =
          List.concat_map (fun f ->
              let name = "cat:" ^ f in
              try
                begin
                  function_summary_library#read_function_summary_string
                    name (read_file (Filename.concat summarydir f));
                  List.map (fun (sec, p) ->
                      f ^ ":" ^ (contract_section_to_string sec) ^ ":"
                      ^ (xpredicate_tag p))
                    (misplaced_summary_predicates
                       (function_summary_library#get_summary name))
                end
              with _ -> (unreadable := f :: !unreadable; []))
            (summary_files ()) in
        begin
          A.equal_string ~msg:"unreadable summaries" ""
            (String.concat "\n" (List.sort compare !unreadable));
          A.equal_string ~msg:"misplaced summary predicates"
            (String.concat "\n" (List.sort compare expected_misplaced))
            (String.concat "\n" (List.sort compare found))
        end);

    TS.launch_tests ()
  end


let () =
  begin
    TS.new_testfile testname lastupdated;
    test_categories ();
    test_library_summaries ();
    TS.exit_file ()
  end
