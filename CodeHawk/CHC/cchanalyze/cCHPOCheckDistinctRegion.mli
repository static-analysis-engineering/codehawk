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


(** Checker of the local supporting proof obligation
    [PDistinctRegion (e, n)].

    The proof obligation is created by the validity check
    (CCHPOCheckValidMem) when the validity of a pointer value [v] (variable
    with sequence number [n]) across a call is reduced to the call not
    affecting [v]'s region: the call preserves all memory except the regions
    of the excluded arguments (e.g., [free(e)]), and the proof obligation
    states that the region of [e] is distinct from the region of [v].

    - violation: the exact value of [e] is (based on) [v]: the call affects
      the region of [v] (e.g., [p = h; free(h); *p]);
    - safe: the exact value of [e] is null, or an address with a global,
      string-literal or stack base;
    - open otherwise (in particular for two different pointer values, which
      may alias). *)

(* cchlib *)
open CCHBasicTypes

(* cchanalyze *)
open CCHAnalysisTypes


(** [check_distinct_region poq e n] checks [PDistinctRegion (e, n)]. *)
val check_distinct_region: po_query_int -> exp -> int -> bool
