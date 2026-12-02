(* =============================================================================
   CodeHawk C Analyzer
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

(** Struct field invariants: the assume side.

    The global contract (globaldefs.xml, element [struct-invariants]) can
    declare, per struct field of pointer type, properties of every value
    stored in that field: [not-null], [valid-mem], [in-scope],
    [lower-bound], [upper-bound] (see [get_field_invariant] in
    [CCHLibTypes.global_contract_int]).

    {b Guarantee side.} Every assignment to a field ([e->f = x], [s.f = x])
    gets primary proof obligations for the properties on [x]: [lower-bound],
    [upper-bound] and [valid-mem] are created for all field assignments of a
    pointer value; [not-null] and [in-scope] are added if the invariant of
    the field declares them
    (CCHPrimaryProofObligations.create_po_assignment).

    {b Assume side} (this module). A proof obligation with predicate
    [not-null], [valid-mem], [in-scope], [lower-bound] or [upper-bound] that
    the regular checker leaves open is discharged if its expression is,
    modulo pointer casts,

    - a read of a field, [e->f] or [s.f], whose invariant declares the
      property, or
    - a local variable for which the symbolic-sets domain shows that every
      value it can hold at this location was assigned, in this function, from
      a read of such a field. The properties of the value ([not-null],
      [lower-bound], [upper-bound]) carry over to the copy. [valid-mem] and
      [in-scope] carry over only if the function is known not to deallocate
      memory ([function_preserves_all_memory] in
      [CCHAnalysisTypes.po_query_int]).

    [upper-bound (t, e)] is discharged only if the size of [t] is at most the
    size of the type the field points to.

    The proof obligation is recorded as safe with a dependency on a global
    assumption that names the field ([struct-invariant:S.f]), so that it is
    reported as discharged against the contract.

    {b Limits.} The invariant is a user assumption that is checked only in
    part:

    - it is assumed at every read, whether or not the proof obligations at
      the assignments to the field are discharged, and also if the field is
      never assigned;
    - only assignments to the field itself get proof obligations: a write
      through the address of the field, a struct assignment, or a library
      call that writes the struct ([memset], [memcpy]) does not;
    - for a direct read, [valid-mem] and [in-scope] assume that the object
      the field points to is not deallocated while the field can still be
      read (e.g., [free(s->f)] followed by a use of [s->f] is not
      detected). *)

(* cchpre *)
open CCHPreTypes

(* cchanalyze *)
open CCHAnalysisTypes


(** [check_struct_invariant poq p] returns true, and records the proof
    obligation of [poq] as safe, if the predicate [p] follows from a declared
    struct field invariant. It returns false if no struct invariants are
    declared. *)
val check_struct_invariant: po_query_int -> po_predicate_t -> bool
