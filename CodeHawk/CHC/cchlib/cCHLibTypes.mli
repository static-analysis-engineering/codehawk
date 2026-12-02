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
open CHNumerical
open CHPretty

(* chutil *)
open CHTraceResult
open CHXmlDocument

(* xprlib *)
open XprTypes

(* cchlib *)
open CCHBasicTypes


(** {1 Machine sizes}

    Adapted from the automatically generated machdep in CIL
 *)

type machine_sizes_t = {
  sizeof_short : xpr_t;
  sizeof_int   : xpr_t;

  sizeof_bool  : xpr_t;
  sizeof_long  : xpr_t;

  sizeof_longlong : xpr_t;
  sizeof_int128   : xpr_t;

  sizeof_ptr      : xpr_t;
  sizeof_enum     : xpr_t;
  sizeof_float    : xpr_t;
  sizeof_double   : xpr_t;

  sizeof_longdouble  : xpr_t;
  sizeof_complex_float: xpr_t;
  sizeof_complex_double: xpr_t;
  sizeof_complex_longdouble: xpr_t;

  sizeof_void        : xpr_t;
  sizeof_fun         : xpr_t;

  alignof_short  : xpr_t;
  alignof_int    : xpr_t;
  alignof_bool   : xpr_t;
  alignof_long   : xpr_t;

  alignof_longlong  : xpr_t;
  alignof_int128    : xpr_t;

  alignof_ptr       : xpr_t;
  alignof_enum      : xpr_t;
  alignof_float     : xpr_t;

  alignof_double    : xpr_t;
  alignof_longdouble: xpr_t;
  alignof_complex_float: xpr_t;
  alignof_complex_double: xpr_t;
  alignof_complex_longdouble: xpr_t;

  alignof_str       : xpr_t;
  alignof_fun       : xpr_t;
  alignof_aligned   : xpr_t;
}

type max_sizes_t = {
  sizeof_int  : int;
  sizeof_float: int;
  sizeof_void : int;
  sizeof_ptr  : int;
  sizeof_fun  : int;
  sizeof_enum : int
  }

class type type_range_int =
  object
    method min: numerical_t
    method max: numerical_t
  end

class type ['a] sumtype_string_converter_int =
  object
    method to_string: 'a -> string
    method from_string: string -> 'a
  end


(** {1 Dictionary}*)

type constantstring = string * bool * int

class type cdictionary_int =
  object

    method reset: unit

    method index_attrparam: attrparam -> int
    method index_attribute: attribute -> int
    method index_attributes: attributes -> int
    method index_attrparam: attrparam -> int
    method index_constant: constant -> int
    method index_exp: exp -> int
    method index_funarg: funarg -> int
    method index_funargs: funarg list -> int
    method index_lhost: lhost -> int
    method index_lval: lval -> int
    method index_opt_lval: lval option -> int
    method index_offset: offset -> int
    method index_typ: typ -> int
    method index_typsig: typsig -> int
    method index_string: string -> int

    method get_attrparam: int -> attrparam
    method get_attribute: int -> attribute
    method get_attributes: int -> attributes
    method get_attrparam: int -> attrparam
    method get_constant: int -> constant
    method get_exp: int -> exp
    method get_funarg: int -> funarg
    method get_funargs: int -> funarg list
    method get_lhost: int -> lhost
    method get_lval: int -> lval
    method get_opt_lval: int -> lval option
    method get_offset: int -> offset
    method get_typ: int -> typ
    method get_typsig: int -> typsig
    method get_string: int -> string

    method read_xml_attributes: ?tag:string -> xml_element_int -> attributes

    method write_xml_exp: ?tag:string -> xml_element_int -> exp -> unit
    method write_xml_exp_opt: ?tag:string -> xml_element_int -> exp option -> unit
    method write_xml_exp_list: ?tag:string -> xml_element_int -> exp list -> unit
    method read_xml_exp : ?tag:string -> xml_element_int -> exp
    method read_xml_exp_opt: ?tag:string -> xml_element_int -> exp option
    method read_xml_exp_list: ?tag:string -> xml_element_int -> exp list

    method read_xml_funarg_list: ?tag:string -> xml_element_int -> funarg list

    method write_xml_lval: ?tag:string -> xml_element_int -> lval -> unit
    method read_xml_lval : ?tag:string -> xml_element_int -> lval
    method read_xml_lval_opt: ?tag:string -> xml_element_int -> lval option

    method write_xml_offset: ?tag:string -> xml_element_int -> offset -> unit
    method read_xml_offset: ?tag:string -> xml_element_int -> offset

    method write_xml_typ : ?tag:string -> xml_element_int -> typ -> unit
    method read_xml_typ  : ?tag:string -> xml_element_int -> typ

    method write_xml_string: ?tag:string -> xml_element_int -> string -> unit
    method read_xml_string : ?tag:string -> xml_element_int -> string

    method write_xml: xml_element_int -> unit
    method read_xml : xml_element_int -> unit

    method toPretty : pretty_t

  end

(** {1 Declarations} *)

type enumitem = string * attributes * exp * location

class type cdeclarations_int =
  object

    method reset: unit

    method index_init: init -> int
    method index_offset_init: offset * init -> int
    method index_typeinfo: typeinfo -> int
    method index_varinfo: varinfo -> int
    method index_fieldinfo: fieldinfo -> int
    method index_compinfo: compinfo -> int
    method index_enumitem: enumitem -> int
    method index_enuminfo: enuminfo -> int
    method index_location: location -> int
    method index_filename: string -> int

    method get_init: int -> init
    method get_offset_init: int -> offset * init
    method get_typeinfo: int -> typeinfo
    method get_varinfo: int -> varinfo
    method get_fieldinfo: int -> fieldinfo
    method get_compinfo: int -> compinfo
    method get_enumitem: int -> enumitem
    method get_enuminfo: int -> enuminfo
    method get_location: int -> location
    method get_filename: int -> string

    method get_opaque_varinfos: varinfo list
    method get_varinfo_by_name: string -> varinfo traceresult
    method has_varinfo_by_name: string -> bool

    method write_xml_init: ?tag:string -> xml_element_int -> init -> unit
    method read_xml_init : ?tag:string -> xml_element_int -> init

    method write_xml_typeinfo: ?tag:string -> xml_element_int -> typeinfo -> unit
    method read_xml_typeinfo : ?tag:string -> xml_element_int -> typeinfo

    method write_xml_varinfo: ?tag:string -> xml_element_int -> varinfo -> unit
    method read_xml_varinfo : ?tag:string -> xml_element_int -> varinfo

    method write_xml_fieldinfo: ?tag:string -> xml_element_int -> fieldinfo -> unit
    method read_xml_fieldinfo : ?tag:string -> xml_element_int -> fieldinfo

    method write_xml_compinfo: ?tag:string -> xml_element_int -> compinfo -> unit
    method read_xml_compinfo : ?tag:string -> xml_element_int -> compinfo

    method write_xml_enumitem: ?tag:string -> xml_element_int -> enumitem -> unit
    method read_xml_enumitem : ?tag:string -> xml_element_int -> enumitem

    method write_xml_enuminfo: ?tag:string -> xml_element_int -> enuminfo -> unit
    method read_xml_enuminfo : ?tag:string -> xml_element_int -> enuminfo

    method write_xml_location: ?tag:string -> xml_element_int -> location -> unit
    method read_xml_location : ?tag:string -> xml_element_int -> location

    method write_xml: xml_element_int -> unit
    method read_xml : xml_element_int -> unit

    method toPretty : pretty_t

  end


(** {1 Context} *)

class type cfg_context_int =
  object ('a)
    method compare: 'a -> int
    method index: int
    method equal: 'a -> bool

    method pop: 'a

    method add_instr: int -> 'a
    method add_stmt: int -> 'a
    method add_return: 'a
    method add_if_expr: 'a
    method add_if_then: 'a
    method add_if_else: 'a
    method add_switch_expr: 'a
    method add_loop: 'a
    method add_goto: 'a

    method get_context: int list
    method get_complexity: int

    method is_return_context: bool

    method write_xml: xml_element_int -> unit
    method to_string: string
    method toPretty: pretty_t
  end


class type exp_context_int =
  object ('a)
    method index: int
    method compare: 'a -> int

    method add_var: 'a
    method add_arg: int -> 'a (* index of argument, starting at 1 *)
    method add_args: int list -> 'a   (* list of argument indices, starting at 1 *)
    method add_addrof: 'a
    method add_binop: int -> 'a   (* first or second operator *)
    method add_cast: 'a
    method add_field_offset: string -> 'a   (* name of the field *)
    method add_lhs: 'a
    method add_rhs: 'a
    method add_ftarget: 'a
    method add_unop: 'a
    method add_index: 'a
    method add_index_offset: 'a
    method add_lval: 'a
    method add_mem: 'a
    method add_deref_read: 'a
    method add_question:  int -> 'a  (* first, second, or third operator *)
    method add_startof: 'a

    method get_context: int list
    method get_complexity: int

    method write_xml: xml_element_int -> unit
    method to_string: string
    method toPretty: pretty_t
  end


class type program_context_int =
  object ('a)

    method compare: 'a -> int
    method construct: cfg_context_int -> exp_context_int -> 'a
    method project_on_cfg: 'a

    method add_instr: int -> 'a
    method add_stmt: int -> 'a
    method add_return: 'a
    method add_if_expr: 'a
    method add_if_then: 'a
    method add_if_else: 'a
    method add_switch_expr: 'a
    method add_loop: 'a
    method add_goto: 'a

    method add_var: 'a
    method add_arg: int -> 'a (* index of argument, starting at 1 *)
    method add_args: int list -> 'a   (* list of argument indices, starting at 1 *)
    method add_addrof: 'a
    method add_binop: int -> 'a   (* first or second operator *)
    method add_cast: 'a
    method add_field_offset: string -> 'a   (* name of the field *)
    method add_lhs: 'a
    method add_rhs: 'a
    method add_ftarget: 'a
    method add_unop: 'a
    method add_index: 'a
    method add_index_offset: 'a
    method add_lval: 'a
    method add_mem: 'a
    method add_deref_read: 'a
    method add_question:  int -> 'a  (* first, second, or third operator *)
    method add_startof: 'a

    method pop: 'a

    method get_cfg_context: cfg_context_int
    method get_exp_context: exp_context_int

    method is_return_context: bool

    method to_string: string
    method toPretty: pretty_t

  end


class type ccontexts_int =
  object

    method reset: unit

    method index_context: program_context_int -> int
    method get_context: int -> program_context_int

    method write_xml_context:
             ?tag:string -> xml_element_int -> program_context_int -> unit
    method read_xml_context:
             ?tag:string -> xml_element_int -> program_context_int

    method write_xml: xml_element_int -> unit
    method read_xml: xml_element_int -> unit

  end

(** {1 Environments} *)

class type file_environment_int =
  object

    method initialize: file -> unit

    (* accessors *)
    method get_globalvar: int -> varinfo traceresult
    method get_globalvars: varinfo list
    method get_globalvar_by_name: string -> varinfo
    method get_comp: int -> compinfo
    method get_enum: string -> enuminfo
    method get_type: string -> typ
    method get_field_type: int -> string -> typ
    method get_field_info: int -> string -> fieldinfo
    method get_type_unrolled: typ -> typ
    method get_external_header: string -> string
    method get_application_functions: varinfo list
    method get_external_functions: varinfo list

    method get_machine_sizes: machine_sizes_t

    (* predicates *)
    method has_globalvar: int -> bool
    method is_external_function: string -> bool
    method has_external_header: string -> bool
    method is_application_function: int -> bool
  end

(** {1 Transformers} *)

class type exp_transformer_int =
object
  method transform_exp   : exp -> exp
  method transform_type  : typ -> typ
  method transform_lval  : lval -> lval
  method transform_lhost : lhost -> lhost
  method transform_offset: offset -> offset
end

class type exp_walker_int =
object
  method walk_exp   : exp -> unit
  method walk_type  : typ -> unit
  method walk_lval  : lval -> unit
  method walk_lhost : lhost -> unit
  method walk_offset: offset -> unit
end


(** {1 Function summary} *)

type api_parameter_t =
  | ParFormal of int           (* starting at 1 *)
  | ParGlobal of string

type s_offset_t =
  | ArgNoOffset
  | ArgFieldOffset of string * s_offset_t
  | ArgIndexOffset of numerical_t * s_offset_t

type s_term_t =
  | ArgValue of api_parameter_t *  s_offset_t
  | LocalVariable of string
  | ExternalState of string
  | ReturnValue
  | NamedConstant of string
  | NumConstant of numerical_t
  | IndexSize of s_term_t
  | ByteSize of s_term_t
  | ArgAddressedValue of s_term_t * s_offset_t
  | ArgNullTerminatorPos of s_term_t
  | ArgSizeOfType of s_term_t
  | ArithmeticExpr of binop * s_term_t * s_term_t
  | FormattedOutputSize of s_term_t
  | Region of s_term_t     (* memory region that is pointed to by s_term *)
  | RuntimeValue
  | ChoiceValue of s_term_t option * s_term_t option (* free to choose between bounds *)
  | MinValue of s_term_t * s_term_t
  (** [MinValue (t1, t2)]: the minimum of the values of [t1] and [t2]; used,
      e.g., for the number of bytes read by strncpy from its source:
      min(n, nullterminator-pos(s2) + 1) (C11 7.24.2.4p2) *)

(** Channels through which a value with the provenance of a pointer
    argument may leave a function (captures(i, C)): C is a subset of
    \{ret\} or all. *)
type capture_channels_t =
  | CapNone
  (** the provenance does not leave the function (Clang [noescape]) *)

  | CapReturn
  (** the provenance may leave the function only through the return value *)

  | CapAll
  (** the provenance may leave the function through any channel (the
      default for a function without a captures declaration; declared
      explicitly when the capture is known, e.g., strtok) *)


(** predicate used in representation of external conditions *)
type xpredicate_t =
  | XAllocationBase of s_term_t
  (** term points to start of allocated region that can be freed *)

  | XControlledResource of string * s_term_t
  (** term is not/must not be tainted *)

  | XBlockWrite of s_term_t * s_term_t
  (** unstructured write of bytes to pointed adress with given length (used as
      a side effect) *)

  | XBuffer of s_term_t * s_term_t
  (** [XBuffer (t1, t2)]: [t1] points to a memory region with at least [t2]
      bytes after pointer *)

  | XConfined of s_term_t
  (** pointer expression is out of scope without leaking references *)

  | XConstTerm of s_term_t
  (** pointed to term is not modified *)

  | XCaptures of s_term_t * capture_channels_t
  (** [XCaptures (t, C)]: a value with the provenance of the pointer [t]
      (an argument) may leave the function only through the channels in [C]:
      stored in a location other than a non-address-taken scalar local,
      returned, converted to an integer (or its representation accessed),
      passed to a parameter with wider captures, or used as an asm operand.
      A frame (side effect); the exact relation of the return value to the
      argument is a separate postcondition. *)

  | XFormattedInput of s_term_t
  (** term corresponds to argument that provides the format string *)

  | XFalse
  (** always false, used as post condition *)

  | XFreed of s_term_t
  (** term pointed to is freed *)

  | XFunctional
  (** function has no observable side effects *)

  | XInitialized of s_term_t
  (** lval denoted is initialized *)

  | XInitializedRange of s_term_t * s_term_t
  (** term pointed to is initialized for t2 length *)

  | XInitializesExternalState of s_term_t * s_term_t
  (** term t2 initializes the external state denoted by t1 *)

  | XExternalStateValue of s_term_t * s_term_t
  (** term t1 has the same value as the external state denoted by t2 *)

  | XInputFormatString of s_term_t
  (** term points to scanf format string *)

  | XInvalidated of s_term_t
  (** term pointed to may not be valid any more *)

  | XNewMemory of s_term_t
  (** term points to newly allocated memory (since the start of the function),
      stack or heap *)

  | XStackAddress of s_term_t
  (** term points to stack memory *)

  | XHeapAddress of s_term_t
  (** term points to heap memory *)

  | XGlobalAddress of s_term_t
  (** term points to global memory *)

  | XNoOverlap of s_term_t * s_term_t
  (** the two pointed-to memory regions do not overlap *)

  | XNotNull of s_term_t
  (** term is not null *)

  | XNull of s_term_t
  (** term is null *)

  | XNotZero of s_term_t
  (** term is not zero *)

  | XNonNegative of s_term_t
  (** term is not negative  *)

  | XNullTerminated of s_term_t
  (** term pointed to is null-terminated *)

  | XOutputFormatString of s_term_t
  (** term points to printf format string *)

  | XPreservesAllMemory
  (** function does not free any external memory *)

  | XPreservesAllMemoryX of s_term_t list
  (** function does not free any external memory except given terms *)

  | XPreservesMemory of s_term_t
  (** function does not free pointed to memory *)

  | XPreservesValue of s_term_t
  (** function does not modify the value of s_term *)

  | XPreservesNullTermination
  (** function does not strip null-terminating bytes *)

  | XPreservesValidity of s_term_t
  (** validity of pointed to resource is maintained *)

  | XRelationalExpr of binop * s_term_t * s_term_t

  | XRepositioned of s_term_t
  (** term pointed to may be freed and reassigned *)

  | XRevBuffer of s_term_t * s_term_t
  (** term points to memory region with at least t2 bytes before pointer *)

  | XTainted of s_term_t * s_term_t option * s_term_t option
  (** value of term is externally controlled with optional lower and upper bound *)

  | XUniquePointer of s_term_t
  (** pointer reference is the only one *)

  | XValidMem of s_term_t
  (** pointed-to memory has not been freed (at time of delivery) *)

  | XPolicyPre of s_term_t * string * string list
  (** the term has to be in one of the given states *)

  | XPolicyValue of s_term_t * string * string option
  (** the term is a newly created policy value and optionally makes a first
      transition *)

  | XPolicyTransition of s_term_t * string * string
(** the term transitions according to a named transition
                                                       in the policy *)
  | XWritesErrno
  (** function must write to errno **)

type postrequest_t = int * xpredicate_t  (* fvid of callee *)

type postassume_t = int * xpredicate_t (* fvid of callee *)

type summary_annotation_t  =
  | ExternalCondition of string
  | EnvironmentCondition of string
  | UnmodeledArgumentDependency of string
  | NoAnnotation

type annotated_xpredicate_t = (xpredicate_t * summary_annotation_t)

(* data structure condition *)
type ds_condition_t = {
    dsc_name: string;
    dsc_ckey : int;
    dsc_fields : xpredicate_t list
  }

type function_summary_t = {
    fs_fname : string;
    fs_domainref: (string * string) option; (* specialized reasoning domain *)
    fs_params : (string * int) list;
    fs_preconditions: annotated_xpredicate_t list;
    fs_postconditions: annotated_xpredicate_t list;
    fs_error_postconditions: annotated_xpredicate_t list;
    fs_sideeffects: annotated_xpredicate_t list
  }


class type function_summary_library_int =
object
  method add_summary_jar: string -> unit
  method read_function_summary_string: string -> string -> unit
  method read_xml_substitute_summary:
           xml_element_int -> string -> unit (* from globaldefs.xml contract *)
  method get_summary : string -> function_summary_t
  method has_summary : string -> string -> bool
  method has_builtin_summary: string -> bool
  method statistics_to_pretty: pretty_t
end


(** {1 Interface dictionary} *)

class type interface_dictionary_int =
  object

    method reset: unit

    method index_api_parameter: api_parameter_t -> int
    method index_s_offset: s_offset_t -> int
    method index_s_term: s_term_t -> int
    method index_xpredicate: xpredicate_t -> int
    method index_postrequest: postrequest_t -> int
    method index_postassume: postassume_t -> int
    method index_ds_condition: ds_condition_t -> int

    method get_api_parameter: int -> api_parameter_t
    method get_s_offset: int -> s_offset_t
    method get_s_term: int -> s_term_t
    method get_xpredicate: int -> xpredicate_t
    method get_postrequest: int -> postrequest_t
    method get_postassume: int -> postassume_t
    method get_ds_condition: int -> ds_condition_t

    method write_xml_api_parameter:
             ?tag:string -> xml_element_int -> api_parameter_t -> unit
    method read_xml_api_parameter:
             ?tag:string -> xml_element_int -> api_parameter_t

    method write_xml_s_term: ?tag:string -> xml_element_int -> s_term_t -> unit
    method read_xml_s_term: ?tag:string -> xml_element_int -> s_term_t

    method write_xml_xpredicate:
             ?tag:string -> xml_element_int -> xpredicate_t -> unit
    method read_xml_xpredicate:
             ?tag:string -> xml_element_int -> xpredicate_t

    method write_xml_postrequest:
             ?tag:string -> xml_element_int -> postrequest_t -> unit

    method read_xml_postrequest:
             ?tag:string -> xml_element_int -> postrequest_t

    method write_xml_ds_condition:
             ?tag:string -> xml_element_int -> ds_condition_t -> unit

    method read_xml_ds_condition:
             ?tag:string -> xml_element_int -> ds_condition_t

    method write_xml: xml_element_int -> unit
    method read_xml : xml_element_int -> unit

    method toPretty: pretty_t

  end


(** {1 Contracts} *)

type contract_instr_t =
  SetVar of int * s_term_t * s_term_t        (* line, lhs, rhs *)

type contract_note_t = {
    cn_tag: string;
    cn_prq: string;
    cn_txt: string
  }

class type function_contract_int =
  object
    method add_postcondition: xpredicate_t -> unit

    (** [add_error_postcondition p] adds [p] to the error postconditions:
        the conditions that hold when the function returns in the error
        outcome, which excludes the success outcome described by the
        out-parameter postconditions (as in the library summaries). The
        error outcome is characterized by a condition on the return value
        (the error discriminator), e.g., [return < 0]. *)
    method add_error_postcondition: xpredicate_t -> unit
    method add_precondition: xpredicate_t -> unit
    method add_sideeffect: xpredicate_t -> unit
    method remove_sideeffect: xpredicate_t -> unit
    method get_name: string
    method get_postcondition_ixs: int list           (* xpredicate indices *)
    method get_precondition_ixs: int list            (* xpredicate indices *)
    method get_sideeffect_ixs: int list              (* xpredicate indices *)
    method get_postconditions: xpredicate_t list
    method get_error_postconditions: xpredicate_t list
    method get_preconditions: xpredicate_t list
    method get_sideeffects: xpredicate_t list
    method get_notes: contract_note_t list
    method get_tagged_notes: string -> contract_note_t list
    method get_instrs: int -> contract_instr_t list
    method read_xml: xml_element_int -> string list -> unit
    method ignore_function: bool (* function stated to originate from header file *)
    method has_instrs: int -> bool
    method write_xmlx: xml_element_int -> unit
    method postconditions_to_pretty: pretty_t
    method preconditions_to_pretty: pretty_t
    method toPretty: pretty_t
  end


class type globalvar_contract_int =
  object
    method set_lower_bound: int -> unit
    method set_upper_bound: int -> unit
    method set_value: int -> unit
    method set_static: unit
    method set_const: unit
    method set_not_null: unit
    method add_initialized_field: string -> unit

    method get_name: string
    method get_lower_bound: int option
    method get_upper_bound: int option
    method get_value: int option
    method is_static: bool
    method is_const: bool
    method is_not_null: bool

    method has_lower_bound: bool
    method has_upper_bound: bool

    method read_xml: xml_element_int -> unit
    method write_xml: xml_element_int -> unit

    method toPretty: pretty_t
  end


class type file_contract_int =
  object
    method reset: unit
    method add_function_contract: string -> string list -> unit
    method add_globalvar_contract: string -> globalvar_contract_int
    method add_precondition: string -> xpredicate_t -> unit
    method add_postcondition: string -> xpredicate_t -> unit
    method add_error_postcondition: string -> xpredicate_t -> unit
    method add_sideeffect: string -> xpredicate_t -> unit
    method collect_file_attributes: unit
    method get_function_contract: string -> function_contract_int
    method get_globalvar_contract: string -> globalvar_contract_int
    method get_globalvar_contracts: globalvar_contract_int list
    method has_function_contract: string -> bool
    method has_globalvar_contract: string -> bool
    method ignore_function: string -> bool
    method read_xml: xml_element_int -> unit
    method write_xmlx: xml_element_int -> unit

    (** Writes the contracts of the external functions of the file, with the
        attributes (and conditions per attribute) and/or contract file they
        come from. *)
    method write_xml_external_contracts: xml_element_int -> unit

    (** Returns true if the function is defined in this file and declared
        chkc_exported. *)
    method is_exported_function: string -> bool

    (** Returns the captures (XCaptures) declared by attributes on a function
        defined in this file. For an exported function they are guarantees,
        checked by primary proof obligations at the capture sinks, and used by
        the callers in this file. *)
    method get_declared_captures: string -> xpredicate_t list

    (** Writes the exported functions of the file with their declared
        contract. *)
    method write_xml_exported_functions: xml_element_int -> unit
    method toPretty: pretty_t
  end


class type global_contract_int =
  object
    method is_nofree: bool
    method read_xml: xml_element_int -> unit

    (** {2 Indirect-call memory assumptions}

        [is_indirect_pam_field f] is true if the global contract declares,
        with the global assumption
        [<ga name="indirect-call-preserves-all-memory" field="f"/>], that
        calls through a function pointer stored in a struct field named [f]
        do not deallocate memory. This is a user-supplied assumption; it is
        not checked. *)
    method is_indirect_pam_field: string -> bool
    method get_indirect_pam_fields: string list

    (** {2 Inferred memory effects}

        Application functions that were inferred, by a fixpoint over the
        call graph of the whole program in the python front end
        (chc.app.MemoryEffects), to never deallocate memory. They are read
        from the file memory_effects.xml in the contract directory:
        [<function name="f" preserves-all-memory="yes"/>]. *)
    method read_xml_memory_effects: xml_element_int -> unit
    method is_inferred_pam: string -> bool

    (** {2 Struct field invariants}

        Per-field invariants declared in the global contract (element
        [struct-invariants]): properties of every value stored in the field,
        out of [not-null], [valid-mem], [in-scope], [lower-bound],
        [upper-bound], [null-terminated]:

        {[
        <struct-invariants>
          <struct name="S">
            <field name="f" properties="not-null,valid-mem"/>
          </struct>
        </struct-invariants>
        ]}

        They give rise to proof obligations at the assignments to the field,
        and are assumed where the field is read; see
        CCHPOCheckStructInvariant for the scheme and its limits. *)
    method read_xml_struct_invariants: xml_element_int -> unit

    (** [get_field_invariant cname fname] returns the declared properties of
        field [fname] in the struct with CIL name [cname]. An anonymous
        struct that is typedef-ed to [T] (CIL name [__anonstruct_T_n]) is
        matched by [T]. Returns the empty list if none are declared. *)
    method get_field_invariant: string -> string -> string list
    method has_struct_invariants: bool
  end


(** {1 System settings} *)


type analysis_kind_t =
  | UndefinedBehaviorAnalysis
  | OutputParameterAnalysis
  | ErrnoWrittenAnalysis


type analysis_level_t =
  | UndefinedBehavior
  (** only indicate undefined behavior (Red) *)

  | ImplementationDefinedBehavior
  (** indicate undefined behavior and implementation defined behavior
      (Red,Purple) (default) *)

  | ValueWrapAround
  (** indicate undefined behavior, implementation-defined behavior, and value
      wrap around of unsigned integers (Red, Purple, Blue) *)


(** Paths and analysis options*)
class type system_settings_int =
  object

    (** {1 Paths}*)

    (** {2 Project path}
        The project path is the path to the top-level directory of the project.
        In case of a single file this is the directory in which the c source
        file resides. In case of a multi-file project this is the directory in
        which the Makefile resides.*)

    method set_projectpath: string -> unit
    method get_projectpath: string

    (** {2 Project name}
        The project name determines the name under which the analysis results
        are stored.*)

    method set_projectname: string -> unit
    method get_projectname: string

    (** {2 C File path}
        The cfile path is the relative path from the project path to the directory
        in which the source file resides. In case of a single file, the file path
        is the empty string.*)

    method set_cfilepath: string -> unit
    method get_cfilepath: string
    method has_cfilepath: bool

    (** {2 C File name}
        The cfilename is the base name of the source file without extension.*)

    method set_cfilename: string -> unit
    method get_cfilename: string

    (** {2 Target path}
        The target path is the (absolute) path to the directory in which the
        parse/analysis results are to be stored.*)

    method set_targetpath: string -> unit
    method get_targetpath: string

    (** {2 Contract path}
        The contract path is the (absolute) path to the directory in which
        contract files reside. This is currently not used and under
        reconsideration.*)
    method set_contractpath: string -> unit
    method get_contractpath: string
    method has_contractpath: bool

    (** {1 Analysis level}
        Currently supports three levels:
        - undefined behavior: only check conditions that may lead to undefined
            behavior
        - implementation-defined behavior: also check conditions that may arise
            because of implementation defined behavior
        - value wrap around: also flag potential value wrap around of unsigned
            integers.*)

    method set_analysis_level: analysis_level_t -> unit
    method is_undefined_only: bool
    method is_implementation_defined: bool
    method is_value_wrap_around: bool

    method set_output_parameter_analysis: unit
    method set_undefined_behavior_analysis: unit
    method set_errno_written_analysis: unit
    method is_undefined_behavior_analysis: bool
    method is_output_parameter_analysis: bool
    method is_errno_written_analysis: bool

    (** {1 Other settings} *)

    method set_verbose: bool -> unit
    method verbose: bool

    (* The [keep_system_includes] is set to false by default. If set to [true]
       (by command-line option), it assumes that functions from system includes
       (specifically, functions from include files whose path starts with '/')
       have been parsed by CIL and are to be included in the analysis.
     *)
    method set_keep_system_includes: bool -> unit
    method keep_system_includes: bool

    method set_wordsize: int -> unit
    method get_wordsize: int
    method has_wordsize: bool

    method set_use_unreachability: unit
    method use_unreachability: bool

  end
