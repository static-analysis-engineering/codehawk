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
(* chlib *)
open CHPretty

(* chutil *)
open CHTraceResult

(* cchlib *)
open CCHBasicTypes
open CCHLibTypes

(* cchpre *)
open CCHPreTypes


val po_predicate_tag: po_predicate_t -> string

val po_predicate_to_pretty: ?full:bool -> po_predicate_t -> pretty_t

val collect_indexed_predicate_expressions: po_predicate_t -> (int * exp) list

(** Argument indices (a, b) of the components of a length min(a, b) in
    ptr-upper-bound and ptr-upper-bound-deref (fixed indices 1, 3, 4); the
    components are collected as separate predicate expressions, so that they
    get their own check variables and invariants. *)
val ptr_upper_bound_min_indices: int * int

(** Argument indices (a, b) of the components of a length min(a, b) in
    initialized-range (fixed indices 1, 2). *)
val initialized_range_min_indices: int * int

(** A call term f(t1, .., tk) of a postcondition (CallValue; well-formed
    for a const function f only) is represented in proof obligation
    expressions as the constant application [CnApp (call_term_name f, ..)].
    [call_term_function name] is [Some f] for [name = call_term_name f]. *)
val call_term_name: string -> string

val call_term_function: string -> string option

(** Argument indices of the components of a value constraint
    [e_err || (e1 op e2)], with [e_err] the comparison [r op' c] of the return
    value [r] that characterizes the error outcome of a postcondition that
    holds in the success outcome only (see
    {!contract_postcondition_to_po_predicate}), or of a value constraint
    [e1 op f(a1, .., ak)] with a call term: [r] at
    [value_constraint_return_index], [e1] at [value_constraint_lhs_index],
    and [e2], or the arguments [a1, .., ak] of the call term, at
    [value_constraint_rhs_index] and following. They get their own check
    variables. *)
val value_constraint_return_index: int

val value_constraint_lhs_index: int

val value_constraint_rhs_index: int

(** [is_ntp_successor e b] is true if [b] is ntp(e) + 1 (modulo casts), the
    number of bytes of [e] up to and including its null terminator. *)
val is_ntp_successor: exp -> exp -> bool

val has_global_vars_in_exp: cfundeclarations_int -> exp -> bool

val is_opaque: po_predicate_t -> bool


(** [violation_status p] is the status recorded for a proof obligation with
    predicate [p] whose condition fails on every execution that reaches it
    (or for which a witness exists): [Purple] if the failure results in
    implementation-defined behavior (conversion to a signed type of a value
    that is not representable, C11 6.3.1.3p3), [Blue] if it results in
    well-defined value wrap-around (unsigned arithmetic, C11 6.2.5p9;
    conversion to an unsigned type, 6.3.1.3p2), and [Red] (undefined
    behavior) otherwise. The analysis level only determines which of these
    are reported (issue 15). *)
val violation_status: po_predicate_t -> po_status_t

val check_assumption_predicates:
  po_predicate_t list -> po_predicate_t -> po_predicate_t option

val offset_to_s_offset: offset -> s_offset_t traceresult

val exp_to_sterm: cfundeclarations_int -> exp -> s_term_t traceresult

val po_predicate_to_xpredicate:
  cfundeclarations_int -> po_predicate_t -> xpredicate_t traceresult

val s_offset_to_offset: typ -> s_offset_t -> offset traceresult

(** Name of the term [CnApp (initial_value_term, [Some (Lval (Var v))], t)]:
    the value of formal [v] on entry to the function (the argument value),
    used at return sites for formals that may be modified. *)
val initial_value_term: string

(** [initial_value_formal e] is [Some (vname, vid)] if [e] is the initial
    value term of formal [vid]. *)
val initial_value_formal: exp -> (string * int) option

(** [sterm_to_exp ~returnexp ~entryvalue fdecls t] instantiates the term [t]
    with the formals of [fdecls] (and [returnexp] for the return value).
    With [entryvalue] (at return sites), a formal that is not known to be
    unmodified ({!CCHUnmodifiedFormals.is_unmodified_formal}) is
    instantiated with its initial value term; a field of such a formal is
    not supported (error). *)
val sterm_to_exp:
  ?returnexp:exp option
  -> ?entryvalue:bool
  -> cfundeclarations_int
  -> s_term_t
  -> exp traceresult

val xpredicate_to_po_predicate:
  ?returnexp:exp option
  -> ?entryvalue:bool
  -> cfundeclarations_int
  -> xpredicate_t
  -> po_predicate_t traceresult


(** [xpredicate_to_contract_po_predicates fdecls p] are the proof-obligation
    predicates of the declared precondition [p] of the function with
    declarations [fdecls], instantiated with its formals, as they are checked
    at its call sites: a buffer or initialized range with an index-size or
    byte-size length gives ptr-upper-bound (and initialized-range for a
    character target type), plus the predicate of
    {!xpredicate_to_po_predicate} if it exists. A plain length (bytes for
    [T a\[static N\]]) is not expanded. *)
val xpredicate_to_contract_po_predicates:
  cfundeclarations_int -> xpredicate_t -> po_predicate_t list traceresult

(** [po_predicate_implies d p] is true if the declared precondition [d]
    implies the condition [p] (e.g., delegated by the function to its api):
    ptr-upper-bound and initialized-range of the same pointer (and the same
    target type, ignoring qualifiers) with a length of [p] that is at most
    the length of [d] (constants compared by value, value-preserving casts
    ignored; [min(a2, x) <= min(a1, x)] for [a2 <= a1]); for ptr-upper-bound
    with different target types, constant lengths compared in bytes
    ([l2 * sizeof(t2) <= l1 * sizeof(t1)], complete types only); not-null of
    the same pointer; ptr-upper-bound-deref of element k (constant) by a
    declared ptr-upper-bound with a constant length, in bytes
    ([(k+1) * sizeof(t2) <= l1 * sizeof(t1)]). Sufficient, not complete. *)
val po_predicate_implies: po_predicate_t -> po_predicate_t -> bool

(** [contract_postcondition_to_po_predicate ~returnexp fdecls errorposts p]
    is the predicate to be checked at a return site with returned expression
    [returnexp] for the contract postcondition [p] of a function with error
    postconditions [errorposts] (the error discriminator). A postcondition
    [( *arg_n).f op t] holds in the success outcome only (as it is applied at
    call sites, see CCHCallTranslator): with a single discriminator
    [return op' c], it is [value-constraint((r op' c) || (( *arg_n).f op t))]
    for the returned expression [r]. Otherwise as
    {!xpredicate_to_po_predicate} (the postcondition is required at every
    return, which is stronger). The arguments of the call are denoted by the
    values of the formals on entry: a formal that may be modified in the
    body is instantiated with its initial value term (see {!sterm_to_exp},
    issue 111). *)
val contract_postcondition_to_po_predicate:
  ?returnexp:exp option
  -> cfundeclarations_int
  -> xpredicate_t list
  -> xpredicate_t
  -> po_predicate_t traceresult
