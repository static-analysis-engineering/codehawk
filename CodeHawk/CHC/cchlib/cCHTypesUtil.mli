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

(* ============================================================================== *
 * Adapted from CIL                                                               *
 * ============================================================================== *)

(* chlib *)
open CHNumerical

(* chutil *)
open CHTraceResult

(* xprlib *)
open XprTypes

(* cchlib *)
open CCHBasicTypes
open CCHLibTypes

val zero: exp
val one: exp

(** [make_constant ~ik n] returns the integer constant with value [n]
    (see {!CCHBasicUtil.big_to_cint} for the representation of values
    [>= 2^63]); raises [CCHFailure] if [n] is outside [[-2^63, 2^64 - 1]]. *)
val make_constant: ?ik:ikind -> numerical_t -> constant

(** [make_constant_exp n] is [Const (make_constant n)]. *)
val make_constant_exp: numerical_t -> exp

val binop_to_xop: binop -> xop_t

val exp_to_xpr: exp -> xpr_t option  (* constants only *)

val is_relational_operator: binop -> bool

val reverse_relational_operator: binop -> binop

val is_signed_type: ikind -> bool

val is_bool_type: ikind -> bool

val is_unsigned_type: ikind -> bool

val is_character_type: ikind -> bool

val ikind_size_leq : ikind -> ikind -> bool

val const_fits_kind: constant -> ikind -> bool

val int_fits_kind: numerical_t -> ikind -> bool

val float_fits_kind: float -> fkind -> bool

val enum_fits_kind: string -> ikind -> bool

val get_typ_attributes: typ -> attribute list

val has_const_attribute: typ -> bool

val has_deref_const_attribute: typ -> bool

val is_not_zero: exp -> bool

val is_safe_int_cast: ikind -> ikind -> bool

(** [check_parse_machine_model ~filename ~sizeof_long ~sizeof_ptr] raises
    CCHFailure if the sizes recorded by the parser for [filename] differ from
    the machine model for the word size in system_settings (or if no word size
    is set). *)
val check_parse_machine_model:
  filename:string -> sizeof_long:int -> sizeof_ptr:int -> unit

val get_safe_upperbound: ikind -> numerical_t

(** [power_of_two k] is [2^k] (for [k >= 0]; [1] otherwise). *)
val power_of_two: int -> numerical_t

val get_safe_lowerbound: ikind -> numerical_t

(** [constant_arg_value e] is the integer value of [e] if [e] is a constant
    (integer, character, or enumeration constant, possibly negated or cast)
    whose value is representable in every integer type it is cast to; [None]
    otherwise (also for casts to non-integer types). Used to evaluate guards
    of conditional pre- and postconditions on call arguments. *)
val constant_arg_value: exp -> numerical_t option

val get_safe_bit_width: ikind -> int

val get_required_minimum_bit_width: int -> int

val type_of_tgt_exp: cfundeclarations_int -> exp -> typ traceresult

val type_of_exp: cfundeclarations_int -> exp -> typ traceresult

val type_of_lval: cfundeclarations_int -> lval -> typ traceresult

val type_of_offset: cfundeclarations_int -> typ -> offset -> typ

val returntype_of_exp: cfundeclarations_int -> exp -> typ traceresult

val is_system_struct: typ -> bool

val is_arithmetic_type: typ -> bool

val is_integral_type: typ -> bool

val is_pointer_type : typ -> bool

val is_string_type: typ -> bool

val is_array_type: typ -> bool

val is_void_type: typ -> bool

val is_struct_type: typ -> bool

val is_scalar_struct_type: typ -> bool

val is_void_ptr_type: typ -> bool

val is_char_star_type: typ -> bool

val is_function_type: typ -> bool

val is_float_type: typ -> bool

val is_unsigned_integral_type: typ -> bool

val is_volatile_type: typ -> bool

val is_constant_string: exp -> bool

val is_enum_constant: string -> exp -> bool

val mk_constant_index_offset: numerical_t -> offset

val get_field_offset: offset -> string * int

val get_scalar_struct_offsets: typ -> offset list

val add_offset: offset -> offset -> offset

val get_field_lval_exp: exp -> string * int

val is_field_offset: offset -> bool

val is_constant_offset: offset -> bool

(** [shift_last_index off n] returns the offset of a pointer with offset [off]
    after adding [n] (in units of its target type) within the innermost array:
    the last constant (integer) index is increased by [n]; a trailing [NoOffset]
    counts as index 0 (as for memory variables). Returns [None] if the last
    index is not an integer constant. *)
val shift_last_index: offset -> numerical_t -> offset option

(** [reachable_region_offset off] returns the offset of the region reachable
    by pointer arithmetic from a pointer with offset [off]: the enclosing array
    if [off] ends in an index (the offset without its last index), otherwise
    the addressed (sub-)object itself. *)
val reachable_region_offset: offset -> offset

(** [offsets_overlap o1 o2] returns true if the memory denoted by [o1] may
    overlap with the memory denoted by [o2] within the same object, i.e., if
    one may be a prefix of the other. Indices are considered distinct only if
    both are integer constants with different values; offsets of different
    shapes (field vs index) are considered to overlap. *)
val offsets_overlap: offset -> offset -> bool

val is_zero_memory_offset: offset -> bool

(** [member_offsets_overlap o1 o2] returns true if the locations at offsets
    [o1] and [o2] in the same object (of the same type) may overlap: false
    only if they select different members of a struct (C11 6.7.2.1p15) or
    different integer-constant indices. Members of a union overlap
    (6.7.2.1p16), unlike in {!offsets_overlap}. *)
val member_offsets_overlap: offset -> offset -> bool

(** [is_strict_offset_prefix o1 o2] returns true if [o1] is a strict prefix
    of [o2], i.e., the location at [o1] contains the location at [o2]
    ([o1] = [0], a memory variable's offset for the object itself, is
    treated as NoOffset). Indices must be equal integer constants. *)
val is_strict_offset_prefix: offset -> offset -> bool

(** [types_may_alias ~strict t1 t2] returns false only if [strict] and the
    effective-type rule (C11 6.5p7) rules out that an object of type [t1] is
    accessed through an lvalue of type [t2] (or vice versa): integer types of
    different width or both non-character, integer vs floating or pointer,
    floating types of different kinds, floating vs pointer. Character types,
    aggregates, unions, and other types may alias anything; integer types
    are compared ignoring signedness; pointer types are all compatible. *)
val types_may_alias: strict:bool -> typ -> typ -> bool

val is_field_lval_exp: exp -> bool

val exp_has_repeated_field: exp -> bool

val size_of_type: cfundeclarations_int -> typ -> xpr_t

val size_of_exp_type: cfundeclarations_int -> exp -> xpr_t

val max_size_of_type: cfundeclarations_int -> typ -> xpr_t option

val max_size_of_exp_type: cfundeclarations_int -> exp -> xpr_t option

val range_of_type: cfundeclarations_int -> typ -> type_range_int

(** [integer_kind_of_type t] is [Some ik] for an integer type [TInt ik] and
    for an enumerated type whose compatible integer type (CIL [ekind], gcc's
    choice) is [ik] (C11 6.7.2.2p4); [None] for other types. *)
val integer_kind_of_type: typ -> ikind option

val byte_offset_of_field: cfundeclarations_int -> fieldinfo -> xpr_t

val get_pointer_expr_target_type: cfundeclarations_int -> exp -> typ traceresult
