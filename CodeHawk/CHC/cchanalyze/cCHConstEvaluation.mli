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

(** Evaluation of const functions on constant arguments.

    A const function ({!CCHSideEffect.is_const_function}: write-free, reads
    only its formals and locals) computes its result from its argument
    values alone, so its result for given argument values can be obtained by
    executing its body. This gives exact postconditions where the invariants
    cannot: e.g., for a switch on a formal with a default case, the
    invariant at the default return cannot express that the formal differs
    from all case values (not convex), so [arg == C ==> return == V] is not
    derivable from the invariants at the return statements.

    The evaluation is exact for the supported subset and fails otherwise
    (giving no result): integer constants, enumeration constants, reads and
    assignments of formals and locals (no offsets), arithmetic whose results
    fit their types (no wrap-around is modeled; casts must preserve the
    value), comparisons, logical operators, conditionals, if, switch (with
    fall-through), loops, break, continue, gotos to statements in an
    enclosing block, return; at most a fixed number of steps. *)

(** [evaluate_const_function fundec args] is the return value of the const
    function [fundec] for the formals [(n, value)] (1-based); [None] if the
    function is not const, or the evaluation reads a formal without a value,
    or leaves the supported subset. *)
val evaluate_const_function:
  CCHBasicTypes.fundec
  -> (int * CHNumerical.numerical_t) list
  -> CHNumerical.numerical_t option


(** [const_case_postconditions fundec] are, for a const function, the
    postconditions [implies(arg_n == C, return == V)] for each case constant
    [C] of a switch on (a cast of) formal [n], with [V] the result of
    evaluating the function with only formal [n] set to [C] (cases for
    which the result depends on other formals or the evaluation fails are
    omitted). Empty for a function that is not const. *)
val const_case_postconditions:
  CCHBasicTypes.fundec -> CCHLibTypes.xpredicate_t list


(** [record_const_case_guarantees fundec] records the
    [const_case_postconditions] of [fundec] as postcondition guarantees in
    its api. Syntactic (independent of invariants): called also for
    functions without open proof obligations, which are not analyzed. *)
val record_const_case_guarantees: CCHBasicTypes.fundec -> unit
