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


(** Call-post-values: success-conditional postconditions on out-parameter
    locations.

    A postcondition such as [( *arg_4).obj_idx < V] that holds only in the
    success outcome of a call (the complement of the callee's error
    discriminator) cannot be applied at the call as a branch: the two
    outcomes are joined right after the call, and no convex domain keeps
    the implication until the caller tests the return value. Instead the
    location is assigned a call-post-value variable [pv] (a
    function-side-effect value: a fixed value assigned only by this call),
    and the fact [success(rv) => pv op V], with [rv] the
    function-return-value variable of the same call, is recorded here. A
    proof-obligation checker that finds [pv] as the value of an expression
    uses the bound if the invariants at the proof obligation establish the
    success condition on [rv]. Since [rv] and [pv] are assigned together by
    the call (also in a loop), a condition on the value of [rv] at the proof
    obligation holds for the execution of the call that produced [pv] (as
    for {!CCHPostInitializedSymbol}).

    The table is filled by the call translator and read by the checkers of
    the same function in the same run. *)

type t = {
    cpv_callee: string;
    cpv_callee_vid: int;
    cpv_line: int;                 (** line of the call *)
    cpv_rv_index: int;             (** index of the function-return-value
                                       variable of the call *)
    cpv_condition: CCHPostInitializedSymbol.condition_t;
    cpv_op: CCHBasicTypes.binop;   (** pv op bound *)
    cpv_bound: CHNumerical.numerical_t;
    cpv_post: CCHLibTypes.xpredicate_t  (** the callee's postcondition (for
                                            the dependency) *)
  }

(** [register fname pv cpv] records the fact for the call-post-value
    variable with index [pv] in function [fname]. *)
val register: string -> int -> t -> unit

val lookup: string -> int -> t option

(** Inclusive upper bound on the value ([None] for [>], [>=], [<>]). *)
val upper_bound: t -> CHNumerical.numerical_t option

(** Inclusive lower bound on the value ([None] for [<], [<=], [<>]). *)
val lower_bound: t -> CHNumerical.numerical_t option

(** [applicable poq v]: the fact for [v] (a call-post-value variable) and
    the invariants used, if the invariants at the proof obligation establish
    the success condition of the call. *)
val applicable:
  CCHAnalysisTypes.po_query_int
  -> CHLanguage.variable_t
  -> (t * int list) option

val to_string: t -> string
