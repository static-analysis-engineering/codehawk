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

(** Side effects of a function that are established by its own proof
    obligations (side-effect guarantees).

    Side effects are distinguished from postconditions (analyzer issue #78):
    a postcondition is a predicate on the state at return; a side effect is
    a frame condition or a property of the execution. The side-effect
    guarantees inferred so far are the captures [captures(i, C)] of the
    pointer parameters (analyzer issue #79): a capture that is undone before
    return still counts, so captures is a property of the execution, not of
    the state at return; and [functional] (modifies nothing) for a
    write-free function. The guarantees are recorded in the api of the
    function (side-effect guarantees) and distributed to the call sites in
    its callers by the python front end, as side-effect assumptions. *)

(* cchlib *)
open CCHBasicTypes

(* cchpre *)
open CCHPreTypes


(** [record_capture_guarantees fundec pos] records, as side-effect
    guarantees in the api of the function, the inferred captures
    [XCaptures (arg i, C)] of its pointer parameters, from the status of the
    capture proof obligations ([PNoCapture]) in [pos] after checking: [C] is
    none if all are safe, ret if only return sinks are not safe; no
    guarantee is recorded otherwise, nor if the proof obligations do not
    correspond exactly to the sinks of the parameter found by
    CCHCaptureAnalysis, nor for an exported function (its callers use its
    declared captures). The guarantees are distributed to the call sites in
    the callers by the python front end, as side-effect assumptions. *)
val record_capture_guarantees: fundec -> proof_obligation_int list -> unit


(** [is_write_free fundec] is true if the function modifies no object that
    outlives its execution: every assignment is to a local variable or formal
    whose address is not taken, and it has no calls, no inline assembly, and
    no try statements. The check is syntactic (conservative) and independent
    of invariants, hence of aliasing between memory regions. *)
val is_write_free: fundec -> bool


(** [is_const_function fundec] is true if the function is write-free and its
    result depends only on the values of its arguments: it reads only its
    formals and locals (no globals, no memory through pointers). GCC const;
    calls to it with equal argument values return equal values. Syntactic
    and conservative. *)
val is_const_function: fundec -> bool


(** [record_functional_guarantee fundec] records [XFunctional] (modifies
    nothing) as a side-effect guarantee in the api of the function if it is
    write-free and not exported (an exported function's callers use its
    declared side effects). Callers skip the abstraction of the objects
    addressed by the arguments, of the call frame, and of the globals. If the
    function is also const ([is_const_function]), [XConstFunction] is
    recorded as well. *)
val record_functional_guarantee: fundec -> unit


(** [record_unmodified_formals fundec] records the formals of the function
    that keep their initial value throughout its execution: they are not
    assigned (by assignment, as the result of a call, or as an output of
    inline assembly), and their address is not taken. Syntactic. *)
val record_unmodified_formals: fundec -> unit


(** [is_unmodified_formal fname vid] is true if formal [vid] of function
    [fname] was recorded by [record_unmodified_formals]: at every point of the
    function its value is the value it had on entry, the argument value. *)
val is_unmodified_formal: string -> int -> bool
