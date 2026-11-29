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

(* chutil *)
open CHPretty

(* cchlib *)
open CCHBasicTypes


(** {1 Capture analysis}

    Determines where, in the body of a function, a value with the provenance
    of a given seed can leave the function (be {e captured}). The seed is
    either the value of a pointer parameter (callee side: establishes the
    guarantee [captures(i, C)] of the function for parameter [i]) or the
    address of a local variable (caller side: decides whether the local
    escapes).

    The analysis is the first step of the design in analyzer issue #79
    (ctests/chc-analyzer-issues.md, "Design: captures(i, C)"). It is purely
    syntactic and flow-insensitive; it does not use invariants or function
    summaries. Its result is a list of {e sinks}; deciding whether a sink is
    acceptable (e.g., a call argument passed to a parameter that does not
    capture, a sink that is unreachable, a value whose memory base is shown
    by the invariants to be different) is left to the proof obligations
    created from the sinks.

    {2 Provenance}

    Provenance is understood as in ISO/IEC TS 6010:2025 (PNVI-ae-udi): a
    pointer to an object can only be obtained by copying a value with the
    provenance of that object, or by converting an integer to a pointer after
    the address of the object has been exposed (converted to an integer, or
    its representation accessed). Comparisons and [sizeof] therefore are not
    captures; conversions to an integer type are.

    {2 Closure}

    The set D of {e copies} is the set of variables that may hold a value
    derived from the seed. A parameter seed starts with D = \{p\}; an address
    seed starts with D empty (the seed is the expression [&x] or the array
    [x] decayed, i.e., [AddrOf (Var x, _)] or [StartOf (Var x, _)]). D is
    extended with [v] for every assignment [v = e] (including the result of
    a call) where [e] is derived from the seed and [v] is {e trackable}: a
    local variable or parameter that is not static, not of an aggregate
    (array, struct, union) type, and whose address is not taken anywhere in
    the function.

    An expression is {e derived} from the seed if its value may carry the
    provenance of the seed:
    - a variable in D;
    - the seed address [&x], [x] decayed, or [&x.f] (address seed);
    - [e +/- k], [e\[k\]] as pointer arithmetic, [(T* ) e], [c ? e1 : e2]
      with a derived operand;
    - [&e->f], [&e\[k\]], [e->arr] (array decay) for a derived [e];
    - the result of a call with a derived argument [j], unless the caller
      indicates that the result cannot carry the provenance of argument [j]
      (see [result_may_carry]).

    A value loaded through a derived pointer ([*e], [e->f]) is not derived:
    it is the content of the object, not its address.

    {2 Sinks}

    Every use of a derived value that is not a dereference base, an operand
    of a comparison, a logical operand, a [sizeof]/[alignof] operand, a cast
    to [void] or [_Bool], or an assignment to a trackable variable is a sink:
    - [CSStore lval]: stored in any other location: a global or static
      variable, memory, an address-taken local, or any (local) aggregate
      (aggregate rule: storing [&y] in a local struct escapes [y]);
    - [CSReturn]: returned;
    - [CSCallArgument (target, j)]: passed as argument [j] (starting from 1)
      of a call to [target] (direct or indirect, including variadic
      arguments);
    - [CSIntegerConversion t]: converted to a non-pointer type [t] other
      than [void] and [_Bool] (exposure);
    - [CSAddressOfCopy vid]: the address of a variable in D is taken (the
      representation of the value becomes accessible, e.g.,
      [memcpy(&b, &p, sizeof p)]);
    - [CSAsmOperand]: an input operand of inline assembly;
    - [CSStoreResult (lval, target, j)]: the result of a call to [target]
      that may carry the provenance of the derived argument [j] is stored in
      [lval], which is not a trackable variable (the value of the sink is the
      argument; one sink per call, for the first such argument).

    {2 Proof obligations and contexts}

    Proof obligations are situated by program contexts (CCHContext), which
    cannot be derived from a location. The proof obligations for the sinks
    are therefore created by the traversal that creates the other proof
    obligations (cCHPrimaryProofObligations), which asks the classification
    methods of {!capture_analysis_int} at each position where a sink can
    occur. The classification is defined once, in this module, and is used
    both by that traversal and by the traversal of this module, which
    computes the list of (located) sinks. That list is an independent
    record of where proof obligations are expected; the two are compared
    after proof-obligation creation (a sink without a proof obligation means
    that the guarantee cannot be derived).

    {2 Soundness}

    Every use of the value of the seed that leaves the tracked copies is a
    sink: copies are only scalar locals whose address is not taken, so no
    value with the provenance of the seed can reach memory except through a
    [CSStore] or [CSAddressOfCopy] sink, and values loaded from memory are
    therefore never derived. The absence of sinks for a seed thus implies
    that the provenance of the seed does not leave the function, under the
    assumption that the function has no undefined behavior (e.g., an
    out-of-bounds pointer into another object), which is established by the
    other proof obligations.
*)


(** {2 Types} *)

(** Seed of the analysis, identified by the vid of the variable. *)
type capture_seed_t =
  | CSeedParameter of int
  (** the value of a (pointer) parameter, on entry *)

  | CSeedAddress of int
  (** the address of a local variable *)


type capture_sink_kind_t =
  | CSStore of lval
  | CSReturn
  | CSCallArgument of exp * int
  (** call target, argument index (starting from 1) *)

  | CSIntegerConversion of typ
  | CSAddressOfCopy of int
  (** vid of the copy whose address is taken *)

  | CSAsmOperand
  | CSStoreResult of lval * exp * int
  (** lhs of the call, call target, index of the carried argument *)


type capture_sink_t = {
    cs_kind: capture_sink_kind_t;
    cs_value: exp;  (** the derived expression that reaches the sink *)
    cs_location: location
  }


(** Result of the analysis for one seed: the closure and the classification
    of uses, and the sinks found by the traversal of this module. *)
class type capture_analysis_int =
  object

    method seed: capture_seed_t

    (** vids of the variables in D (sorted) *)
    method copies: int list

    method is_copy: int -> bool

    (** [derived e] is true if the value of [e] may carry the provenance of
        the seed *)
    method derived: exp -> bool

    (** [store_is_sink lval] is true if storing a derived value in [lval] is
        a sink, i.e., [lval] is not a trackable variable *)
    method store_is_sink: lval -> bool

    (** [conversion_is_sink t e] is true if the cast [(t) e] is a sink: [e]
        is derived and [t] is not a pointer type, [void], or [_Bool] *)
    method conversion_is_sink: typ -> exp -> bool

    (** [address_of_is_sink lval] is true if [&lval] (or [lval] decayed) is
        a sink: the address of a copy *)
    method address_of_is_sink: lval -> bool

    (** [call_result_sink lval target args] returns [Some (j, a)] if storing
        the result of the call [lval = target(args)] is a sink
        ([CSStoreResult]): [a] is the first derived argument (index [j])
        whose provenance the result may carry, and [lval] is not trackable *)
    method call_result_sink: lval -> exp -> exp list -> (int * exp) option

    (** [is_pointer_comparison op e1 e2] is true if [e1 op e2] is CIL's form
        of a comparison of two pointers: [op] is a comparison operator and
        both operands are conversions of a pointer-typed expression to an
        integer type (CIL translates [p == 0] into
        [(unsigned long)p == (unsigned long)(int * )0]). These conversions
        are not sinks: a comparison of pointers does not expose the address
        (TS 6010). A comparison of a converted pointer with an integer (e.g.,
        [(uintptr_t)p == 0x1000]) does not have this form, and its
        conversion remains a sink. *)
    method is_pointer_comparison: binop -> exp -> exp -> bool

    (** sinks in program order, as found by the traversal of this module *)
    method sinks: capture_sink_t list

  end


(** {2 Analysis} *)

(** [analyze_block_captures ~unroll ~trackable ~result_may_carry seed body]
    computes the copies and sinks of [seed] in [body].

    - [unroll] unrolls a type (resolving typedefs), used to recognize pointer
      and [_Bool] types in casts;
    - [is_pointer_exp e] returns true if [e] has a pointer type (used to
      recognize CIL's form of pointer comparisons); the default is false,
      which treats all conversions in comparisons as sinks;
    - [trackable vid] returns true if the variable with [vid] is a non-static
      local variable or parameter of scalar type of the function; the
      analysis itself excludes variables whose address is taken in [body];
    - [result_may_carry target j] returns false only if the result of a call
      to [target] cannot carry the provenance of argument [j] (e.g., because
      its return type is not a pointer type); the default is true.
*)
val analyze_block_captures:
  unroll:(typ -> typ)
  -> ?is_pointer_exp:(exp -> bool)
  -> trackable:(int -> bool)
  -> ?result_may_carry:(exp -> int -> bool)
  -> capture_seed_t
  -> block
  -> capture_analysis_int


(** [analyze_function_captures fdec seed] computes the copies and sinks of
    [seed] in the body of [fdec], with the types unrolled in the file
    environment, the trackable variables taken from the declarations of
    [fdec], and a call result considered to carry the provenance of its
    arguments unless the return type of the target is known and is not a
    pointer type. *)
val analyze_function_captures: fundec -> capture_seed_t -> capture_analysis_int


(** {2 Printing} *)

val capture_sink_kind_to_string: capture_sink_kind_t -> string

(** short tag of the kind of sink, used in serialization: "st" (store), "ret",
    "arg", "cv" (conversion), "ao" (address of copy), "asm", "sr" (store of
    call result) *)
val capture_sink_kind_tag: capture_sink_kind_t -> string

val capture_sink_to_pretty: capture_sink_t -> pretty_t
