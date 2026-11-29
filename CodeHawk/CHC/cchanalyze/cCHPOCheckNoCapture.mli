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
    the pointer parameter [p]. The proof obligations are created as local 
    supporting proof obligations at the sinks found by the capture analysis; 
    their outcome determines the capture channels of the parameter, not a 
    defect.

    Only an exact value invariant on [e] ([inv#expr]) is used; symbolic
    bounds are bounds, not values, and say nothing about provenance.

    - Safe: the value of [e] is the null pointer, an address with a global,
      string-literal, or (callee) stack base, or the initial value of a
      global variable or of another parameter (the provenance of another
      argument is covered by the proof obligations of that parameter).
    - Violation: the value of [e] is the initial value of [p], possibly with
      an offset, at a sink of kind store, return, conversion, address of a
      copy, or inline-assembly operand. For a return sink the violation
      means that [p] is captured through the return value (channel ret).
      As for all violations, it holds for the executions that reach the
      sink.
    - Open: otherwise. A call argument or a stored call result is never a
      violation here: whether it captures depends on the captures guarantee
      of the callee, which is not yet used (step 3 of the design); its
      diagnostic says so.
*)

val check_no_capture:
  po_query_int
  -> varinfo
  -> exp
  -> CCHCaptureAnalysis.capture_sink_kind_t
  -> bool
