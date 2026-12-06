(* =============================================================================
   CodeHawk C Analyzer
   Author: Henny Sipma
   ------------------------------------------------------------------------------
   The MIT License (MIT)

   Copyright (c) 2005-2019 Kestrel Technology LLC
   Copyright (c) 2020-2023 Henny B. Sipma
   Copyright (c) 2024-2026 Aarno Labs LLC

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

(* cchpre *)
open CCHPreTypes

(* cchanalyze *)
open CCHAnalysisTypes


(** [record_postconditions fundec env invio] records, as postcondition
    guarantees in the api of the function, the relations of the return value
    found in the invariants at the return statement (if there is a single
    one): a constant or range; the value of a parameter at entry
    ([return == arg n]); and, only if the function is write-free
    ({!CCHSideEffect.is_write_free}), the value of a global variable
    ([return == g]) or of a struct field or scalar addressed by a pointer
    parameter ([return == ( *arg n).f]): the relation is found with the
    value at entry, which is then also the value at return. Write-freedom is
    required instead of the invariants, because the invariants do not
    account for writes through other pointers that may alias. *)
val record_postconditions:
  fundec -> c_environment_int -> invariant_io_int -> unit


(** [record_preserved_values fundec env invio] records, as side-effect
    guarantees in the api of the function, preserves-value(( *arg n).f) for
    each scalar or struct field addressed by a pointer parameter that has its
    entry value at every return statement according to the invariants
    (which account for writes through pointers that may alias it, and for
    calls). Not recorded for a write-free function (functional) or an
    exported function (declared side effects). *)
val record_preserved_values:
  fundec -> c_environment_int -> invariant_io_int -> unit
