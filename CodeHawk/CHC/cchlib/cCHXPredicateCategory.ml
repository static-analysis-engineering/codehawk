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
open CCHLibTypes


type xpredicate_category_t =
  | XCatState
  | XCatPrecondition
  | XCatPostcondition
  | XCatMemoryEffect
  | XCatObservableEffect
  | XCatExempt


type contract_section_t =
  | SecPrecondition
  | SecPostcondition
  | SecErrorPostcondition
  | SecSideEffect


(* No wildcard: a new constructor must be classified explicitly. *)
let rec xpredicate_category (p: xpredicate_t): xpredicate_category_t =
  match p with
  (* one-state predicates *)
  | XAllocationBase _      (* pre: freeable; post: returned allocation *)
  | XBuffer _
  | XConfined _
  | XGlobalAddress _
  | XHeapAddress _
  | XInitialized _
  | XInitializedRange _
  | XNoOverlap _
  | XNonNegative _
  | XNotNull _
  | XNotZero _
  | XNull _
  | XNullTerminated _
  | XRelationalExpr _
  | XRevBuffer _
  | XStackAddress _
  | XUniquePointer _
  | XValidMem _ -> XCatState

  (* preconditions only *)
  | XControlledResource _
  | XInputFormatString _
  | XOutputFormatString _
  | XPolicyPre _ -> XCatPrecondition

  (* postconditions only *)
  | XExternalStateValue _
  | XFalse
  | XNewMemory _           (* allocated since the start of the call *)
  | XPolicyValue _
  | XPreservesValue _      (* x_post = x_pre, a named location *)
  | XTainted _ -> XCatPostcondition

  (* memory effects *)
  | XBlockWrite _
  | XConstTerm _
  | XFormattedInput _      (* objects addressed by arguments n.. may be
                              modified; the initialization of the first
                              [return] of them is a postcondition (deferred) *)
  | XFreed _
  | XFunctional            (* modifies nothing *)
  | XConstFunction         (* modifies nothing; result depends on arguments
                              only *)
  | XInvalidated _
  | XPreservesAllMemory    (* frees nothing *)
  | XPreservesAllMemoryX _ (* frees only the listed terms *)
  | XPreservesMemory _
  | XPreservesNullTermination
  | XPreservesValidity _
  | XRepositioned _ -> XCatMemoryEffect

  (* observable effects *)
  | XCaptures _
  | XInitializesExternalState _
  | XPolicyTransition _ -> XCatObservableEffect

  | XWritesErrno -> XCatExempt

  (* the category of the predicate that holds under the guard *)
  | XConditional (_, p) -> xpredicate_category p


let is_side_effect (p: xpredicate_t): bool =
  match xpredicate_category p with
  | XCatMemoryEffect | XCatObservableEffect -> true
  | _ -> false


let is_allowed_in_section (sec: contract_section_t) (p: xpredicate_t): bool =
  match (xpredicate_category p, sec) with
  | (XCatExempt, _) -> true
  | (XCatState, (SecPrecondition | SecPostcondition | SecErrorPostcondition)) ->
     true
  | (XCatPrecondition, SecPrecondition) -> true
  | (XCatPostcondition, (SecPostcondition | SecErrorPostcondition)) -> true
  | ((XCatMemoryEffect | XCatObservableEffect), SecSideEffect) -> true
  | _ -> false


let misplaced_predicates
      (sections: (contract_section_t * xpredicate_t list) list)
    : (contract_section_t * xpredicate_t) list =
  List.concat_map (fun (sec, preds) ->
      List.filter_map (fun p ->
          if is_allowed_in_section sec p then None else Some (sec, p)) preds)
    sections


let misplaced_summary_predicates (fs: function_summary_t)
    : (contract_section_t * xpredicate_t) list =
  misplaced_predicates
    [(SecPrecondition, List.map fst fs.fs_preconditions);
     (SecPostcondition, List.map fst fs.fs_postconditions);
     (SecErrorPostcondition, List.map fst fs.fs_error_postconditions);
     (SecSideEffect, List.map fst fs.fs_sideeffects)]


let xpredicate_category_to_string (c: xpredicate_category_t): string =
  match c with
  | XCatState -> "state"
  | XCatPrecondition -> "precondition"
  | XCatPostcondition -> "postcondition"
  | XCatMemoryEffect -> "memory-effect"
  | XCatObservableEffect -> "observable-effect"
  | XCatExempt -> "exempt"


let contract_section_to_string (s: contract_section_t): string =
  match s with
  | SecPrecondition -> "precondition"
  | SecPostcondition -> "postcondition"
  | SecErrorPostcondition -> "error-postcondition"
  | SecSideEffect -> "side-effect"
