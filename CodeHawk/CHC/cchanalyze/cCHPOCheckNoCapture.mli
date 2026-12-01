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
open CCHBasicTypes

(* cchanalyze *)
open CCHAnalysisTypes


(** {1 Checker for PNoCapture}

    [PNoCapture (p, e, k)] states that the value of [e], at a capture sink of
    kind [k] (see {!CCHCaptureAnalysis}), does not carry the provenance of
    the pointer parameter [p]. The proof obligations are local supporting
    proof obligations at the sinks found by the capture analysis, whose
    outcome determines the inferred captures of the parameter (not a
    defect; see [CCHSideEffect.record_capture_guarantees]), or, for an
    exported function with declared captures, primary proof obligations
    (guarantees).

    Only an exact value invariant on [e] ([inv#expr]) is used; symbolic
    bounds are bounds, not values, and say nothing about provenance.

    - Safe: the value of [e] is the null pointer, an address with a global,
      string-literal, or (callee) stack base, or the initial value of a
      global variable or of another parameter (the provenance of another
      argument is covered by the proof obligations of that parameter).
    - Safe (call argument [j] of a direct call): the callee declares or
      guarantees [captures(j, none)], or [captures(j, ret)] with a pointer
      return type (the result is then a derived value, tracked by the
      capture analysis of this function). With ret and a non-pointer return
      type, the argument may be exposed through an integer: open.
    - Safe (stored call result): the callee declares or guarantees
      [captures(j, none)].
    - The captures of the callee come from its library summary, the
      declared captures of an exported function defined in the same file,
      its file contract (contract file, companions, attributes on the
      declaration), or the post assumptions of the call site (guarantees
      inferred for the callee in an earlier round, distributed by the python
      front end); the strongest applies. The proof depends on it
      ([PostAssumption]).
    - Violation: the value of [e] is the initial value of [p], possibly with
      an offset, at a sink of kind store, return, conversion, address of a
      copy, or inline-assembly operand. For a return sink the violation
      means that [p] is captured through the return value (channel ret).
      A stored call result is a violation if the callee declares
      [captures(j, ret)] and a postcondition that relates the return value
      to argument [j] (e.g., memcpy: [return == s1]), and the argument is
      (based on) the initial value of [p]. As for all violations, it holds
      for the executions that reach the sink.
    - Open: otherwise, including the arguments of indirect calls and
      callees without captures.
*)

val check_no_capture:
  po_query_int
  -> varinfo
  -> exp
  -> CCHCaptureAnalysis.capture_sink_kind_t
  -> bool
