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

(** Categories of external predicates (analyzer issue #78).

    Every external predicate ({!CCHLibTypes.xpredicate_t}) belongs to exactly
    one category, which determines the sections of a function contract or
    library summary in which it may appear:

    - a {b precondition} must hold on entry (caller obligation);
    - a {b postcondition} is a state predicate that must hold on return,
      optionally for one outcome only (error postconditions); it may relate
      the post-state to the pre-state of named locations
      (e.g. preserves-value(x): x_post = x_pre);
    - a {b side effect} (C11 5.1.2.3p2) is either
      - a {b memory effect}: which objects may be modified or freed. Its
        meaning is a two-state postcondition over the complement: every
        caller-visible location that is not listed has the same value (and
        every block not listed remains valid) on return; intermediate changes
        that are restored are allowed; or
      - an {b observable effect}: an effect that is observable during
        execution, not only in the state on return (pointer capture, policy
        transitions, external state).

    The section of a predicate is fixed by its category; it is not a matter
    of where the predicate is written. *)

open CCHLibTypes


type xpredicate_category_t =
  | XCatState
  (** one-state predicate: valid as precondition, postcondition, and error
      postcondition (e.g. not-null, buffer, initialized) *)

  | XCatPrecondition
  (** only meaningful as a precondition (e.g. format strings, no-overlap) *)

  | XCatPostcondition
  (** only meaningful as a (error) postcondition: refers to the call itself
      or relates the post-state to the pre-state (e.g. new-memory,
      preserves-value, false) *)

  | XCatMemoryEffect
  (** side effect: objects that may be modified or freed *)

  | XCatObservableEffect
  (** side effect observable during execution *)

  | XCatExempt
  (** not classified; left where it is (writes-errno: has users outside
      CodeHawk, decision 2026-11-30) *)


(** The sections of a function summary or function contract. *)
type contract_section_t =
  | SecPrecondition
  | SecPostcondition
  | SecErrorPostcondition
  | SecSideEffect


val xpredicate_category: xpredicate_t -> xpredicate_category_t


(** [is_side_effect p] is true if [p] is a memory or observable effect. *)
val is_side_effect: xpredicate_t -> bool


(** [is_allowed_in_section sec p] is true if [p] may appear in section [sec].
    Exempt predicates are allowed in every section. *)
val is_allowed_in_section: contract_section_t -> xpredicate_t -> bool


(** [misplaced_predicates sections] returns the predicates that are not
    allowed in the section in which they appear, paired with that section. *)
val misplaced_predicates:
  (contract_section_t * xpredicate_t list) list
  -> (contract_section_t * xpredicate_t) list


(** The predicates of a library summary that are not allowed in their
    section. *)
val misplaced_summary_predicates:
  function_summary_t -> (contract_section_t * xpredicate_t) list


val xpredicate_category_to_string: xpredicate_category_t -> string

val contract_section_to_string: contract_section_t -> string
