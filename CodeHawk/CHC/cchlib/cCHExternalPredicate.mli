(* =============================================================================
   CodeHawk C Analyzer
   Author: Henny Sipma
   ------------------------------------------------------------------------------
   The MIT License (MIT)

   Copyright (c) 2005-2019 Kestrel Technology LLC
   Copyright (c) 2020-2022 Henny B. Sipma
   Copyright (c) 2023-2026 Aarno Labs LLC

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
open CHXmlDocument

(* cchlib *)
open CCHLibTypes


val xpredicate_tag: xpredicate_t -> string

val s_term_to_pretty: s_term_t -> pretty_t

val xpredicate_to_pretty: xpredicate_t -> pretty_t

val s_term_to_dfs_string: s_term_t -> string

val xpredicate_to_dfs_string: xpredicate_t -> string

val get_term_parameters: s_term_t -> int list

val get_xpredicate_parameters: xpredicate_t -> int list

val get_xpredicate_global_variables: xpredicate_t -> string list

val simplify_sterm: s_term_t -> s_term_t

(** [xpredicate_relates_return_to_arg i p] is true if [p] relates the return
    value to the value of argument [i] (1-based) such that the return value
    may carry the provenance of the argument: a comparison other than [!=]
    between the return value (possibly offset, or its region) and the value
    of argument [i] (possibly offset, or its region), e.g., [return == s1]
    (memcpy), [return >= s] and [region(return) == region(s)] (strchr). *)
val xpredicate_relates_return_to_arg: int -> xpredicate_t -> bool

(** [eval_xguard guard args] evaluates the guard of an [XConditional] for the
    arguments [args] of a call, from the syntax of the argument only:
    [Some true] if it holds, [Some false] if it does not, [None] if unknown
    (e.g., a pointer variable). Guards are [XNotNull] and [XNull] of an
    argument; a null pointer constant (C11 6.3.2.3p3) is null; the address
    of a named object or function, an array, and a string literal are not
    null. A guard [XRelationalExpr (op, arg n, NumConstant c)] is evaluated
    with [intvalue], which gives the integer value of an argument expression
    if it is known (a constant; default: unknown). *)
val eval_xguard:
  ?intvalue:(CCHBasicTypes.exp -> CHNumerical.numerical_t option)
  -> xpredicate_t
  -> CCHBasicTypes.exp list
  -> bool option

(** [resolve_xconditionals args preds] replaces each [XConditional (g, p)]
    in the postconditions [preds] of a call with arguments [args] by [p] if
    the guard [g] holds syntactically (see [eval_xguard]), and removes it
    otherwise (a postcondition that may not hold is not used). *)
val resolve_xconditionals:
  ?intvalue:(CCHBasicTypes.exp -> CHNumerical.numerical_t option)
  -> CCHBasicTypes.exp list
  -> xpredicate_t list
  -> xpredicate_t list

(** [captures_declaration_conflicts posts sides] returns the side effects
    [XCaptures (arg i, CapNone)] in [sides] that contradict a postcondition
    in [posts] that relates the return value to argument [i] (see
    [xpredicate_relates_return_to_arg]): such an argument may leave the
    function through the return value, so its captures must include ret
    (well-formedness of summaries and contracts). *)
val captures_declaration_conflicts:
  xpredicate_t list -> xpredicate_t list -> xpredicate_t list

val simplify_xpredicate: xpredicate_t -> xpredicate_t

val read_xml_term:
  xml_element_int
  -> ?lvars:string list
  -> ?gvars:string list
  -> (string * int) list
  -> s_term_t

val read_xml_apply:
  xml_element_int list
  -> ?lvars: string list
  -> ?gvars: string list
  -> (string * int) list
  -> (xml_element_int * string * s_term_t list)

val read_xml_xpredicate:
  xml_element_int
  -> ?gvars:string list
  -> (string * int) list
  -> xpredicate_t list

val read_xml_instr:
  xml_element_int
  -> ?lvars:string list
  -> (string * int) list
  -> contract_instr_t

val write_xmlx_xpredicate:
  xml_element_int -> (string * int) list -> xpredicate_t -> unit
