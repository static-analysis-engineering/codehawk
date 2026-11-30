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


(** {1 Captures of a callee}

    The captures [captures(j, C)] that a caller may use for parameter [j] of a
    direct callee, shared by the checker of the capture proof obligations
    (CCHPOCheckNoCapture) and the escape analysis of address-taken locals
    (CCHEnvironment). *)

(** Where the captures come from. *)
type capture_source_t =
  | CapFromSummary
  (** library summary *)

  | CapFromDeclared
  (** declared captures of an exported function defined in the file of the
      caller (checked by primary proof obligations in its body) *)

  | CapFromContract
  (** file contract: contract file, companions, attributes on the
      declaration *)

  | CapFromGuarantee
  (** side-effect assumptions of the call sites of the callee in the
      caller: side-effect guarantees inferred for an application function
      in an earlier round, distributed by the python front end (the same
      for all call sites of a callee); no postconditions are used (the post
      assumptions of the call sites do not distinguish outcomes) *)

val capture_source_to_string: capture_source_t -> string

(** [callee_captures ~caller fname fvid j] returns the captures of parameter
    [j] (1-based) of the direct callee [fname] (vid [fvid]) as seen from
    the function [caller]: the channels, the predicate (the dependency), the
    postconditions of the callee that hold on every outcome of the call (for
    the relation of the return value to the argument; a postcondition of the
    success outcome alone is excluded, and so are the post assumptions of
    the call sites, which do not distinguish outcomes), and the source. The sources are tried in the order
    summary, declared (exported, same file), contract, guarantee; within the
    first source that applies, several captures of [j] all hold and the
    strongest is returned. [None] if there are none (callers assume
    all). *)
val callee_captures:
  caller:string
  -> string
  -> int
  -> int
  -> (capture_channels_t * xpredicate_t * xpredicate_t list * capture_source_t)
       option
