(* =============================================================================
   CodeHawk C Analyzer
   Author: Henny Sipma
   ------------------------------------------------------------------------------
   The MIT License (MIT)

   Copyright (c) 2024-2026  Aarno Labs LLC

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
open CHTimingLog

(* cchlib *)
open CCHBasicTypes
open CCHLibTypes
open CCHTypesToPretty


(* Terms in the argument of __chkc_post__ (a C expression, parsed by CIL):
   chkc_arg(i)          the value of argument i (1-based)
   chkc_return          the return value
   integer constant     the constant (enumeration constants are folded by CIL)
   *t, ( *t).f, t->f     the value of the object addressed by t, or a struct
                        field of it (fields may be nested)
   t1 + t2, t1 - t2, t1 * t2
   f(t1, .., tn)        the value returned by function f for the values of the
                        terms (CallValue; well-formed only for a const
                        function: checked where the term is used) *)
let rec attrparam_to_s_term (p: attrparam): s_term_t option =
  let num (i: int) = NumConstant (CHNumerical.mkNumerical i) in
  match p with
  | ACons ("chkc_arg", [AInt i]) when i >= 1 ->
     Some (ArgValue (ParFormal i, ArgNoOffset))
  | ACons ("chkc_return", []) -> Some ReturnValue
  | AInt i -> Some (num i)
  | AUnOp (Neg, AInt i) -> Some (num (-i))
  | AStar t ->
     Option.map (fun t -> ArgAddressedValue (t, ArgNoOffset)) (attrparam_to_s_term t)
  | ADot (t, f) ->
     (* the field offsets of an addressed value, outermost last *)
     let rec fields (q: attrparam) (acc: string list) =
       match q with
       | ADot (q1, g) -> fields q1 (g :: acc)
       | AStar base -> Some (base, acc)
       | _ -> None in
     (match fields t [f] with
      | Some (base, fl) ->
         let soff =
           List.fold_right (fun g o -> ArgFieldOffset (g, o)) fl ArgNoOffset in
         Option.map (fun b -> ArgAddressedValue (b, soff)) (attrparam_to_s_term base)
      | None -> None)
  | ABinOp ((PlusA | MinusA | Mult) as op, a1, a2) ->
     (match (attrparam_to_s_term a1, attrparam_to_s_term a2) with
      | (Some t1, Some t2) -> Some (ArithmeticExpr (op, t1, t2))
      | _ -> None)
  | ACons (f, args) when f <> "chkc_arg" && f <> "chkc_return" ->
     let terms = List.map attrparam_to_s_term args in
     if List.for_all Option.is_some terms then
       Some (CallValue (f, List.map Option.get terms))
     else
       None
  | _ -> None


(* The predicate of __chkc_post__: a comparison of two terms. *)
let attrparam_to_xpredicate (p: attrparam): xpredicate_t option =
  match p with
  | ABinOp ((Lt | Le | Gt | Ge | Eq | Ne) as op, a1, a2) ->
     (match (attrparam_to_s_term a1, attrparam_to_s_term a2) with
      | (Some t1, Some t2) -> Some (XRelationalExpr (op, t1, t2))
      | _ -> None)
  | _ -> None


(* The value of an integer constant expression in an attribute parameter
   (after preprocessing, e.g., OS_MAX_PATH_LEN + OS_FS_PHYS_NAME_LEN):
   integer constants combined with +, -, *. *)
let rec attrparam_int_value (p: attrparam): int option =
  match p with
  | AInt n -> Some n
  | ABinOp ((PlusA | MinusA | Mult) as op, a1, a2) ->
     (match (attrparam_int_value a1, attrparam_int_value a2) with
      | (Some v1, Some v2) ->
         Some (match op with
               | PlusA -> v1 + v2
               | MinusA -> v1 - v2
               | _ -> v1 * v2)
      | _ -> None)
  | _ -> None


let convert_attribute_to_function_conditions
      ?(single_object: int -> bool = fun _ -> false)
      (name: string)
      (attr: attribute):(xpredicate_t list * xpredicate_t list * xpredicate_t list) =

  let arg (i: int) = ArgValue (ParFormal i, ArgNoOffset) in

  (* the extent of an access without size-index: one object of the
     pointed-to type (gcc), if that type is a complete object type;
     unknown otherwise (void *, incomplete or unknown types) *)
  let nosize_extent (refindex: int): s_term_t =
    if single_object refindex then
      IndexSize (NumConstant CHNumerical.numerical_one)
    else
      RuntimeValue in

  match attr with
  | Attr (("access" | "chkc_access"), attrparams) ->
     let (pre, side) =
       (match attrparams with
        | [ACons ("read_only", []); AInt refindex] ->
           ([XBuffer (arg refindex, nosize_extent refindex)], [])

        (* the size is a number of elements of the target type (bytes for
           void * ), as in gcc: an index size *)
        | [ACons ("read_only", []); AInt refindex; AInt sizeindex] ->
           ([XBuffer (arg refindex, IndexSize (arg sizeindex))], [])

        | [ACons (("write_only" | "read_write"), []); AInt refindex] ->
           let ext = nosize_extent refindex in
           ([XBuffer (arg refindex, ext)], [XBlockWrite (arg refindex, ext)])

        | [ACons (("write_only" | "read_write"), []);
           AInt refindex; AInt sizeindex] ->
           ([XBuffer (arg refindex, IndexSize (arg sizeindex))],
            [XBlockWrite (arg refindex, arg sizeindex)])

        | _  ->
           begin
             log_info
               ("attribute conversion for %s: attribute parameters %s not "
                ^^ "recognized [%s:%d]")
               name
               (String.concat ", " (List.map attrparam_to_string attrparams))
               __FILE__ __LINE__;
             ([], [])
           end) in

     (pre, [], side)

  (* GCC const (renamed aconst by CIL): the function modifies nothing, a
     memory effect, not a postcondition; and its return value depends only
     on the values of its arguments (XConstFunction). *)
  | Attr ("aconst", []) ->
     ([], [], [XFunctional; XConstFunction])

  | Attr (("format" | "chkc_format"), attrparams) ->
     let pre =
       (match attrparams with
        | [ACons ("printf", []); AInt stringindex; AInt _firsttocheck] ->
           [XOutputFormatString (arg stringindex)]
        | [ACons ("scanf", []); AInt stringindex; AInt _firsttocheck] ->
           [XInputFormatString (arg stringindex)]
        | _ ->
           begin
             log_info
               ("attribute conversion for %s: attribute parameters %s not "
                ^^ "recognized [%s:%d]")
               name
               (String.concat ", " (List.map attrparam_to_string attrparams))
               __FILE__ __LINE__;
             []
           end) in
     (pre, [], [])

  | Attr ("malloc", attrparams) ->
     let post =
       (match attrparams with
        | []
          | [ACons ("free", [])]
          | [ACons ("free", []); AInt 1]->
           [XNewMemory ReturnValue;
            XHeapAddress ReturnValue;
            XAllocationBase ReturnValue]
        | _ ->
           begin
             log_info
               ("attribute conversion for %s: attribute parameters %s not "
                  ^^ "recognized [%s:%d]")
               name
               (String.concat ", " (List.map attrparam_to_string attrparams))
               __FILE__ __LINE__;
             []
           end) in
     ([], post, [])

  | Attr (("nonnull" | "chkc_nonnull"), attrparams) ->
     let pre =
       List.fold_left (fun acc attrparam ->
           match attrparam with
           | AInt i -> (XNotNull (arg i)) :: acc
           | _ ->
              begin
                log_info
                  ("attribute conversion for %s: parameter %s not recognized "
                   ^^ "(excluded) [%s:%d]")
                  name
                  (attrparam_to_string attrparam)
                  __FILE__ __LINE__;
                acc
              end) [] attrparams in
     (pre, [], [])

  | Attr ("noreturn", []) ->
     ([], [XFalse], [])

  | Attr (("null_terminated_string_arg"
          | "chkc_null_terminated_string_arg"), attrparams) ->
     let pre =
       List.fold_left (fun acc attrparam ->
           match attrparam with
           | AInt i -> (XNullTerminated (arg i)) :: acc
           | _ ->
              begin
                log_info
                  ("attribute conversion for %s: parameter %s not recognized "
                   ^^ "(excluded) [%s:%d]")
                  name
                  (attrparam_to_string attrparam)
                  __FILE__ __LINE__;
                acc
              end) [] attrparams in
     (pre, [], [])

  (* bounded string argument (CodeHawk only): argument i points to a
     character array that is readable and initialized up to and including
     its first null character, or for n characters if it has no null
     character among its first n (strnlen-like reads, e.g. OSAL names and
     paths: C23 7.26.5.2 memchr). Not-null is a separate attribute
     (chkc_nonnull); a readable range of at least one character implies it,
     but the attribute does not state it. *)
  | Attr ("chkc_bounded_string_arg", [AInt i; nparam])
       when i >= 1
            && (match attrparam_int_value nparam with
                | Some n -> n >= 1
                | _ -> false) ->
     let n = Option.get (attrparam_int_value nparam) in
     let num (k: int) = NumConstant (CHNumerical.mkNumerical k) in
     let len =
       MinValue
         (num n, ArithmeticExpr (PlusA, ArgNullTerminatorPos (arg i), num 1)) in
     ([XInitializedRange (arg i, IndexSize len)], [], [])

  (* bound given by an argument: __chkc_bounded_string_arg__(i, chkc_arg(j)),
     e.g. strnlen-like functions (OS_strnlen(s, maxlen)) *)
  | Attr ("chkc_bounded_string_arg", [AInt i; ACons ("chkc_arg", [AInt j])])
       when i >= 1 && j >= 1 && i <> j ->
     let num (k: int) = NumConstant (CHNumerical.mkNumerical k) in
     let len =
       MinValue
         (arg j, ArithmeticExpr (PlusA, ArgNullTerminatorPos (arg i), num 1)) in
     ([XInitializedRange (arg i, IndexSize len)], [], [])

  | Attr ("chkc_bounded_string_arg", attrparams) ->
     begin
       log_info
         ("attribute conversion for %s: chkc_bounded_string_arg parameters %s "
          ^^ "not recognized (argument index and positive constant or chkc_arg(j) "
          ^^ "expected) [%s:%d]")
         name
         (String.concat ", " (List.map attrparam_to_string attrparams))
         __FILE__ __LINE__;
       ([], [], [])
     end

  | Attr ("pure", []) ->
     ([], [], [XFunctional])

  | Attr ("returns_nonnull", []) ->
     ([], [XNotNull ReturnValue], [])

  | Attr ("chkc_returns_addressed_initialized", []) ->
     ([], [XInitialized (ArgAddressedValue (ReturnValue, ArgNoOffset))], [])

  | Attr ("chkc_returns_null_terminated_string", []) ->
     ([], [XNullTerminated ReturnValue], [])

  | Attr ("chkc_preserves_all_memory", []) ->
     ([], [], [XPreservesAllMemory])

  (* out-parameter postcondition: the object pointed to by argument i is
     initialized on return. If the function declares an error discriminator
     (chkc_error_returns_*, see convert_attribute_to_error_postconditions),
     it holds in the success outcome only. *)
  | Attr ("chkc_initializes", attrparams) ->
     let post =
       List.fold_left (fun acc attrparam ->
           match attrparam with
           | AInt i ->
              (XInitialized (ArgAddressedValue (arg i, ArgNoOffset))) :: acc
           | _ ->
              begin
                log_info
                  ("attribute conversion for %s: parameter %s not recognized "
                   ^^ "(excluded) [%s:%d]")
                  name
                  (attrparam_to_string attrparam)
                  __FILE__ __LINE__;
                acc
              end) [] attrparams in
     ([], post, [])

  | Attr (("chkc_captures_none" | "chkc_captures_ret" | "chkc_captures_all")
          as aname,
          attrparams) ->
     let channels =
       match aname with
       | "chkc_captures_none" -> CapNone
       | "chkc_captures_ret" -> CapReturn
       | _ -> CapAll in
     let se =
       List.fold_left (fun acc attrparam ->
           match attrparam with
           | AInt i when i >= 1 -> (XCaptures (arg i, channels)) :: acc
           | _ ->
              begin
                log_info
                  ("attribute conversion for %s: parameter %s not recognized "
                   ^^ "(excluded) [%s:%d]")
                  name
                  (attrparam_to_string attrparam)
                  __FILE__ __LINE__;
                acc
              end) [] attrparams in
     ([], [], List.rev se)

  | Attr ("chkc_preserves_memory", attrparams) ->
     let se =
       List.fold_left (fun acc attrparam ->
           match attrparam with
           | AInt i -> (XPreservesMemory (arg i)) :: acc
           | _ ->
              begin
                log_info
                  ("attribute conversion for %s: parameter %s not recognized "
                   ^^ "(excluded) [%s:%d]")
                  name
                  (attrparam_to_string attrparam)
                  __FILE__ __LINE__;
                acc
              end) [] attrparams in
     ([], [], se)

  (* postcondition: a comparison of terms (see attrparam_to_s_term); with an
     error discriminator (chkc_error_returns_* ) it holds in the success
     outcome only *)
  | Attr ("chkc_post", [p]) ->
     (match attrparam_to_xpredicate p with
      | Some post -> ([], [post], [])
      | None ->
         begin
           log_info
             ("attribute conversion for %s: postcondition %s not recognized "
              ^^ "(excluded) [%s:%d]")
             name (attrparam_to_string p) __FILE__ __LINE__;
           ([], [], [])
         end)

  | _ -> ([], [], [])


(* Error discriminators: the condition on the return value that
   characterizes the error outcome of a function. As in the library
   summaries, the error postconditions and the (out-parameter)
   postconditions describe mutually exclusive outcomes: the success outcome
   is the complement of the discriminator.

   chkc_error_returns_lt(c)   error iff return <  c
   chkc_error_returns_le(c)   error iff return <= c
   chkc_error_returns_gt(c)   error iff return >  c
   chkc_error_returns_ge(c)   error iff return >= c
   chkc_error_returns_eq(c)   error iff return == c
   chkc_error_returns_ne(c)   error iff return != c
   chkc_error_returns_null    error iff return == NULL *)
let convert_attribute_to_error_postconditions
      (name: string) (attr: attribute): xpredicate_t list =
  let intparam (p: attrparam): int option =
    match p with
    | AInt i -> Some i
    | AUnOp (Neg, AInt i) -> Some (-i)
    | _ -> None in
  let relational (op: binop) (params: attrparam list) =
    match params with
    | [p] ->
       (match intparam p with
        | Some c ->
           [XRelationalExpr
              (op, ReturnValue, NumConstant (CHNumerical.mkNumerical c))]
        | None ->
           begin
             log_info
               ("attribute conversion for %s: error discriminator parameter "
                ^^ "%s not recognized [%s:%d]")
               name (attrparam_to_string p) __FILE__ __LINE__;
             []
           end)
    | _ -> [] in
  match attr with
  | Attr ("chkc_error_returns_lt", params) -> relational Lt params
  | Attr ("chkc_error_returns_le", params) -> relational Le params
  | Attr ("chkc_error_returns_gt", params) -> relational Gt params
  | Attr ("chkc_error_returns_ge", params) -> relational Ge params
  | Attr ("chkc_error_returns_eq", params) -> relational Eq params
  | Attr ("chkc_error_returns_ne", params) -> relational Ne params
  | Attr ("chkc_error_returns_null", []) -> [XNull ReturnValue]
  | _ -> []


(* Array parameters declared with static (C11 6.7.6.3p7): T a[static N]
   requires the argument to point to the first element of an array of at
   least N elements, hence non-null. CIL adjusts the parameter to a pointer
   with the attributes arraylen(N) and static; a[static n], with n an earlier
   parameter, gives arraylen(n) (ACons). Without static the size has no
   meaning (the adjustment discards it), so no precondition is derived. *)
let convert_array_parameters_to_preconditions
      (name: string)
      (bytesize: typ -> CHNumerical.numerical_t option)
      (fargs: funarg list): xpredicate_t list =
  let arg (i: int) = ArgValue (ParFormal i, ArgNoOffset) in
  let paramindex (pname: string): int option =
    let rec find l i =
      match l with
      | [] -> None
      | (n, _, _) :: tl -> if n = pname then Some i else find tl (i + 1) in
    find fargs 1 in
  let has_static attrs =
    List.exists (fun a -> match a with Attr ("static", []) -> true | _ -> false)
      attrs in
  let arraylen attrs =
    List.fold_left (fun acc a ->
        match acc, a with
        | None, Attr ("arraylen", [p]) -> Some p
        | _ -> acc) None attrs in
  let notrecognized (i: int) (msg: string) =
    log_info
      ("array parameter %d of %s: %s; only not-null derived [%s:%d]")
      i name msg __FILE__ __LINE__ in
  List.concat
    (List.mapi (fun i0 (_, ty, _) ->
         let i = i0 + 1 in
         match ty with
         | TPtr (tgt, attrs) when has_static attrs ->
            let size =
              match (arraylen attrs, bytesize tgt) with
              | (Some (AInt n), Some elsize) when n > 0 ->
                 [XBuffer
                    (arg i,
                     ByteSize
                       (NumConstant ((CHNumerical.mkNumerical n)#mult elsize)))]
              | (Some (AInt _), Some _) -> []   (* [static 0]: no bytes *)
              | (Some (ACons (pname, [])), Some elsize) ->
                 (match paramindex pname with
                  | Some j when j < i ->
                     let len =
                       if elsize#equal CHNumerical.numerical_one then
                         arg j
                       else
                         ArithmeticExpr (Mult, arg j, NumConstant elsize) in
                     [XBuffer (arg i, ByteSize len)]
                  | _ ->
                     begin
                       notrecognized i ("size " ^ pname ^ " is not an earlier parameter");
                       []
                     end)
              | (Some p, Some _) ->
                 begin
                   notrecognized i ("size " ^ (attrparam_to_string p) ^ " not supported");
                   []
                 end
              | (None, _) ->
                 begin
                   notrecognized i "static without arraylen";
                   []
                 end
              | (_, None) ->
                 begin
                   notrecognized i "element size not constant";
                   []
                 end in
            (XNotNull (arg i)) :: size
         | _ -> []) fargs)


let convert_parameter_attributes_to_sideeffects
      (fargs: funarg list): xpredicate_t list =
  List.concat
    (List.mapi (fun i0 (_, _, attrs) ->
         if List.exists (fun a ->
                match a with Attr ("noescape", []) -> true | _ -> false) attrs then
           [XCaptures (ArgValue (ParFormal (i0 + 1), ArgNoOffset), CapNone)]
         else
           []) fargs)


let is_contract_marker_attribute (attr: attribute): bool =
  match attr with
  | Attr (("chkc_requires_none" | "chkc_effects_unknown"), []) -> true
  | _ -> false


let is_exported_attribute (attr: attribute): bool =
  match attr with
  | Attr ("chkc_exported", []) -> true
  | _ -> false


let attribute_update_globalvar_contract
      (gvarc: globalvar_contract_int) (attr: attribute) =
  match attr with
  | Attr ("chkc_le", [AInt i]) -> gvarc#set_upper_bound i
  | Attr ("chkc_lt", [AInt i]) -> gvarc#set_upper_bound (i-1)
  | Attr ("chkc_ge", [AInt i]) -> gvarc#set_lower_bound i
  | Attr ("chkc_gt", [AInt i]) -> gvarc#set_lower_bound (i+1)
  | Attr ("chkc_value", [AInt i]) -> gvarc#set_value i
  | Attr ("chkc_static", []) -> gvarc#set_static
  | Attr ("chkc_const", []) -> gvarc#set_const
  | Attr ("chkc_not_null", []) -> gvarc#set_not_null
  | Attr (s, attrparams) ->
     log_info
       ("global variable attribute %s for %s with %d parameters not "
        ^^ "recognized [%s:%d]")
       s
       gvarc#get_name
       (List.length attrparams)
       __FILE__ __LINE__
