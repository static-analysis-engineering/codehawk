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

(** Formals that keep their initial value (the argument value) throughout
    the execution of a function.

    Used to instantiate postconditions at return sites (a postcondition is
    stated over the argument values: a formal that may have been modified
    is instantiated with its initial value, see
    [CCHPOPredicate.contract_postcondition_to_po_predicate]) and by the
    checkers that relate a formal to the argument value. *)

(* cchlib *)
open CCHBasicTypes


(** [unmodified_formals fundec] returns the vids of the formals of [fundec]
    that are not assigned (by assignment, as the result of a call, or as an
    output of inline assembly) and whose address is not taken. Syntactic. *)
val unmodified_formals: fundec -> int list


(** [record_unmodified_formals fundec] records [unmodified_formals fundec]
    for the function. *)
val record_unmodified_formals: fundec -> unit


(** [is_unmodified_formal fname vid] is true if formal [vid] of function
    [fname] was recorded by [record_unmodified_formals]: at every point of the
    function its value is the value it had on entry, the argument value.
    False if nothing was recorded for [fname]. *)
val is_unmodified_formal: string -> int -> bool
