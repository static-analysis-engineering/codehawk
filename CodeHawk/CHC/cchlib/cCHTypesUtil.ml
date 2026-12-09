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
open CHCommon
open CHNumerical
open CHPretty

(* chutil *)
open CHLogger
open CHTraceResult

(* xprlib *)
open Xsimplify
open Xprt
open XprTypes

(* cchlib *)
open CCHBasicTypes
open CCHDictionary
open CCHLibTypes
open CCHMachineSizes
open CCHSettings
open CCHSumTypeSerializer
open CCHTypesSize
open CCHTypesCompare
open CCHTypesToPretty
open CCHUtilities

module B = Big_int_Z
module H = Hashtbl
module TR = CHTraceResult


let fenv = CCHFileEnvironment.file_environment

let p2s = CHPrettyUtil.pretty_to_string

let eloc (line: int): string = __FILE__ ^ ":" ^ (string_of_int line)
let elocm (line: int): string = (eloc line) ^ ": "


let binop_to_xop (op:binop):xop_t =
  match op with
  | PlusA | PlusPI | IndexPI -> XPlus
  | MinusA | MinusPI | MinusPP -> XMinus
  | Mult -> XMult
  | Div -> XDiv
  | Mod -> XMod
  | Shiftlt -> XShiftlt
  | Shiftrt -> XShiftrt
  | Lt -> XLt
  | Gt -> XGt
  | Le -> XLe
  | Ge -> XGe
  | Eq -> XEq
  | Ne -> XNe
  | BAnd -> XBAnd
  | BXor -> XBXor
  | BOr -> XBOr
  | LAnd -> XLAnd
  | LOr -> XLOr

let rec exp_to_xpr (exp:exp):xpr_t option =
  try
    match exp with
    | Const (CInt (i64, ik, _)) ->
       Some (num_constant_expr (mkNumerical_big (CCHBasicUtil.cint_to_big i64 ik)))
    (* XMod is the Euclidean remainder; C % (C11 6.5.5p6) has the sign of
       the dividend: they coincide only for unsigned operands *)
    | BinOp (Mod, _, _, ty)
         when (match fenv#get_type_unrolled ty with
               | TInt ((IUChar | IUInt | IUShort | IULong | IULongLong), _) ->
                  false
               | _ -> true) -> None
    | BinOp (op, e1, e2, _)  ->
       begin
         match (exp_to_xpr e1, exp_to_xpr e2) with
         | (Some x1, Some x2) -> Some (XOp (binop_to_xop op, [x1; x2]))
         | _ -> None
       end
    | _ -> None
  with _ -> None

let is_relational_operator (op:binop) =
  match op with
  | Lt | Gt | Le | Ge | Eq | Ne | LAnd | LOr -> true
  | _ -> false

let reverse_relational_operator (op:binop) =
  match op with
  | Lt -> Ge
  | Le -> Gt
  | Ge -> Lt
  | Gt -> Le
  | Eq -> Ne
  | Ne -> Eq
  | _ ->
     raise (CCHFailure (LBLOCK [STR "unable to reverse operator ";
                                 STR (binop_to_print_string op)]))

let zero = Const (CInt (Int64.of_int 0,IInt,None))
let one  = Const (CInt (Int64.of_int 1,IInt,None))

(* Integer constants are represented as CInt (int64, ikind); see
   CCHBasicUtil.big_to_cint for the representation of values >= 2^63. *)
let make_constant ?(ik=IInt) (n: numerical_t): constant =
  match CCHBasicUtil.big_to_cint ~ik n#getNum with
  | Some (i64, ik') -> CInt (i64, ik', None)
  | None ->
     raise
       (CCHFailure
          (LBLOCK [
               STR "Integer constant outside the representable range ";
               STR "[-2^63, 2^64 - 1]: ";
               STR n#toString]))

let make_constant_exp (n:numerical_t) = Const (make_constant n)

let void_type   = TVoid([])
let int_type    = TInt(IInt, [])
let uint_type   = TInt(IUInt, [])
let _long_type   = TInt(ILong, [])
let ulong_type  = TInt(IULong, [])
let char_type   = TInt(IChar, [])
let _bool_type   = TInt(IBool, [])

let char_ptr_type = TPtr(char_type, [])
let _char_const_ptr_type = TPtr(TInt(IChar, [Attr("const", [])]), [])
let string_literal_type = char_ptr_type

let void_ptr_type = TPtr(void_type, [])
let _int_ptr_type  = TPtr(int_type, [])
let _uint_ptr_type = TPtr(uint_type, [])

let wchar_type    = int_type            (* ***check: machine dependent *** *)
let sizeof_type  = ulong_type           (* ***check: machine dependent *** *)

let _double_type  = TFloat(FDouble, [])


let get_typ_attributes (t:typ) =
  match t with
  | TVoid a -> a
  | TInt (_,a) -> a
  | TFloat (_,a) -> a
  | TPtr (_,a) -> a
  | TArray (_,_,a) -> a
  | TFun (_,_,_,a) -> a
  | TNamed (_,a) -> a
  | TComp (_,a) -> a
  | TEnum (_,a) -> a
  | TBuiltin_va_list a -> a


(* The integer kind of an integer or enumerated type. An object of enumerated
   type has the representation and range of its compatible integer type
   (C11 6.7.2.2p4) and may hold any value of that type, not only the
   enumeration constants; CIL's ekind is gcc's choice (unsigned int if no
   enumeration constant is negative, a narrower type for packed enums). *)
let integer_kind_of_type (t: typ): ikind option =
  match fenv#get_type_unrolled t with
  | TInt (ik, _) -> Some ik
  | TEnum (ename, _) -> Some (fenv#get_enum ename).ekind
  | _ -> None


let is_enum_constant (ename:string) (exp:exp) =
  let einfo = fenv#get_enum ename in
  let eexps = List.map (fun (_, _, e, _) -> e) einfo.eitems in
  List.exists (fun e -> (exp_compare e exp) = 0) eexps


let maxval w signed =
  let x = if signed then w-1 else w in
  let v = B.power_int_positive_int 2 x in
  (mkNumerical_big v)#sub numerical_one


let minval w =
  let v = B.power_int_positive_int 2 (w-1) in
  (mkNumerical_big v)#neg


let mk_constant_index_offset (n: numerical_t): offset =
  Index (Const (make_constant n), NoOffset)


let rec is_field_offset offset =
  match offset with
  | NoOffset -> false
  | Index (_, offset) -> is_field_offset offset
  | Field (_, NoOffset) -> true
  | Field (_, offset) -> is_field_offset offset


let rec add_offset base_offset offset =
  match base_offset with
  | NoOffset -> offset
  | Index (e, ioffset) -> Index (e, add_offset ioffset offset)
  | Field (f, foffset) -> Field (f, add_offset foffset offset)


let rec is_constant_offset offset =
  match offset with
  | NoOffset -> true
  | Field (_, o) -> is_constant_offset o
  | Index (e, o) -> is_constant_index_exp e && is_constant_offset o


and is_constant_index_exp e =
  match e with
  | Const (CInt _) -> true
  | Const (CChr _) -> true
  | Const (CEnum _) -> true
  | SizeOf _ | SizeOfE _ -> true
  | _ -> false


(* value of an index expression that is an integer constant *)
let integer_index_value (e: exp): numerical_t option =
  match e with
  | Const (CInt (i64, ik, _)) ->
     Some (mkNumerical_big (CCHBasicUtil.cint_to_big i64 ik))
  | _ -> None


let rec shift_last_index (off: offset) (n: numerical_t): offset option =
  match off with
  | NoOffset ->
     if n#equal numerical_zero then
       Some NoOffset
     else
       Some (mk_constant_index_offset n)
  | Index (e, NoOffset) ->
     (match integer_index_value e with
      | Some c -> Some (mk_constant_index_offset (c#add n))
      | None -> None)
  | Index (e, o) ->
     Option.map (fun o' -> Index (e, o')) (shift_last_index o n)
  | Field (f, o) ->
     Option.map (fun o' -> Field (f, o')) (shift_last_index o n)


let rec reachable_region_offset (off: offset): offset =
  match off with
  | NoOffset -> NoOffset
  | Index (_, NoOffset) -> NoOffset
  | Index (e, o) -> Index (e, reachable_region_offset o)
  | Field (f, o) -> Field (f, reachable_region_offset o)


let rec offsets_overlap (o1: offset) (o2: offset): bool =
  match (o1, o2) with
  | (NoOffset, _) | (_, NoOffset) -> true
  | (Field ((f1, k1), r1), Field ((f2, k2), r2)) ->
     f1 = f2 && k1 = k2 && offsets_overlap r1 r2
  | (Index (e1, r1), Index (e2, r2)) ->
     (match (integer_index_value e1, integer_index_value e2) with
      | (Some n1, Some n2) -> n1#equal n2 && offsets_overlap r1 r2
      | _ -> true)
  | _ -> true


(* Same object, offsets o1 and o2 (same type of the object): the locations
   are disjoint only if they select different members of a struct
   (C11 6.7.2.1p15) or different integer-constant indices; members of a union
   overlap (6.7.2.1p16); other combinations (variable index, index vs field,
   unknown composite) are considered overlapping. *)
let rec member_offsets_overlap (o1: offset) (o2: offset): bool =
  match (o1, o2) with
  | (NoOffset, _) | (_, NoOffset) -> true
  | (Field ((f1, k1), r1), Field ((f2, k2), r2)) when k1 = k2 ->
     if f1 = f2 then
       member_offsets_overlap r1 r2
     else
       (try not (fenv#get_comp k1).cstruct with _ -> true)
  | (Index (e1, r1), Index (e2, r2)) ->
     (match (integer_index_value e1, integer_index_value e2) with
      | (Some n1, Some n2) -> n1#equal n2 && member_offsets_overlap r1 r2
      | _ -> true)
  | _ -> true


(* true if [o1] is a strict prefix of [o2] (the location at [o1] contains the
   location at [o2]); index 0 of a memory variable is the object itself
   (NoOffset). *)
let is_strict_offset_prefix (o1: offset) (o2: offset): bool =
  let norm o =
    match o with
    | Index (e, NoOffset)
         when (match integer_index_value e with
               | Some n -> n#equal numerical_zero
               | None -> false) -> NoOffset
    | _ -> o in
  let rec aux o1 o2 =
    match (o1, o2) with
    | (NoOffset, NoOffset) -> false
    | (NoOffset, _) -> true
    | (Field ((f1, k1), r1), Field ((f2, k2), r2)) ->
       f1 = f2 && k1 = k2 && aux r1 r2
    | (Index (e1, r1), Index (e2, r2)) ->
       (match (integer_index_value e1, integer_index_value e2) with
        | (Some n1, Some n2) -> n1#equal n2 && aux r1 r2
        | _ -> false)
    | _ -> false in
  aux (norm o1) o2


(* Effective-type rule, C11 6.5p7: an object may be accessed through an lvalue
   of a type compatible with its effective type (6.2.7; qualifiers ignored),
   the signed or unsigned variant of it, an aggregate or union type that
   contains it, or a character type. Integer types are compared by their
   unsigned variant (an enumerated type by its compatible integer type,
   6.7.2.2p4); all pointer types are considered compatible (pointers to
   compatible or void types may be converted, and the analysis does not
   track the pointed-to types of pointer values); aggregates, unions, void
   and other types are compatible with everything. *)
let types_may_alias ~(strict: bool) (t1: typ) (t2: typ): bool =
  let unsigned_kind (ik: ikind) =
    match ik with
    | IChar | ISChar | IUChar -> IUChar
    | IShort | IUShort -> IUShort
    | IInt | IUInt -> IUInt
    | ILong | IULong -> IULong
    | ILongLong | IULongLong -> IULongLong
    | IInt128 | IUInt128 -> IUInt128
    | IBool -> IBool in
  let kind (t: typ) =
    match t with
    | TInt (ik, _) -> `Int ik
    | TEnum _ ->
       (match integer_kind_of_type t with Some ik -> `Int ik | None -> `Other)
    | TFloat (fk, _) -> `Float fk
    | TPtr _ -> `Ptr
    | _ -> `Other in
  (not strict)
  || (try
        let k1 = kind (fenv#get_type_unrolled t1) in
        let k2 = kind (fenv#get_type_unrolled t2) in
        match (k1, k2) with
        | (`Other, _) | (_, `Other) -> true
        | (`Int ik, _) when unsigned_kind ik = IUChar -> true
        | (_, `Int ik) when unsigned_kind ik = IUChar -> true
        | (`Int ik1, `Int ik2) -> unsigned_kind ik1 = unsigned_kind ik2
        | (`Float fk1, `Float fk2) -> fk1 = fk2
        | (`Ptr, `Ptr) -> true
        | _ -> false
      with _ -> true)


let rec is_constant_string (e:exp) =
  match e with
  | Const (CStr _) -> true
  | CastE (_,x) -> is_constant_string x
  | _ -> false


let is_zero_memory_offset (offset: offset): bool =
  match offset with
  | NoOffset -> true
  | Index (Const (CInt (i64, _, _)), NoOffset) -> i64 = Int64.zero
  | _ -> false


let rec type_of_exp (fdecls: cfundeclarations_int) (x: exp): typ traceresult =
  let ty_r =
    match x with
    | Const (CInt (_, ik, _)) -> Ok (TInt (ik,[]))
    | Const (CChr _) -> Ok int_type
    | Const (CStr _) -> Ok string_literal_type
    | Const (CWStr _) -> Ok (TPtr (wchar_type,[]))
    | Const (CReal (_, fk,_)) -> Ok (TFloat (fk, []))
    | Const (CEnum (tag, _, _)) -> type_of_exp fdecls tag
    | Lval lv -> type_of_lval fdecls lv
    | SizeOf _ | SizeOfE _ | SizeOfStr _ -> Ok sizeof_type
    | AlignOf _ | AlignOfE _ -> Ok sizeof_type
    | UnOp (_, _, t)
      | BinOp (_, _, _, t)
      | Question (_, _, _, t)
      | CastE (t, _) -> Ok t
    | AddrOf lv ->
       TR.tbind
         ~msg:((elocm __LINE__) ^ "AddrOf " ^ (p2s (lval_to_pretty lv)))
         (fun t -> Ok (TPtr (t, [])))
         (type_of_lval fdecls lv)
    | AddrOfLabel _ -> Ok void_ptr_type
    | StartOf lv ->
       TR.tbind (fun tx ->
	 match tx with
	 | TArray (t, _, a) -> Ok (TPtr (t, a))
	 | otherTyp ->
            Error [(elocm __LINE__);
                   "type_of_exp: StartOf on a non-array: "
                   ^ (p2s (typ_to_pretty otherTyp))])
         (TR.tmap fenv#get_type_unrolled (type_of_lval fdecls lv))
    | FnApp (_, exp, _) ->
       TR.tbind (fun tx ->
           match tx with
           | TFun (t, _, _, _) -> Ok t
           | _ -> Ok (TVoid []))
         (type_of_exp fdecls exp)
    | CnApp (_, _, t) -> Ok t in
  TR.tmap fenv#get_type_unrolled ty_r


and returntype_of_exp (fdecls:cfundeclarations_int) (x:exp): typ traceresult =
  TR.tbind
    ~msg:((elocm __LINE__) ^ "x: " ^ (p2s (exp_to_pretty x)))
    (fun ty ->
      match ty with
      | TFun (t, _, _, _) -> Ok t
      | _ ->
         Error [(elocm __LINE__);
                "x: " ^ (p2s (exp_to_pretty x));
                "expected a function type, but found " ^ (p2s (typ_to_pretty ty))])
    (type_of_exp fdecls x)


and type_of_tgt_exp (fdecls:cfundeclarations_int) (e: exp): typ traceresult =
  TR.tbind
  ~msg:((elocm __LINE__) ^ "e: " ^ (p2s (exp_to_pretty e)))
  (fun ty ->
    match ty with
    | TPtr (t, _) -> Ok t
    | _ ->
       Error [(elocm __LINE__);
              "e: " ^ (p2s (exp_to_pretty e));
              "expected a pointer type, but found " ^ (p2s (typ_to_pretty ty))])
  (type_of_exp fdecls e)


and type_of_lval (fdecls:cfundeclarations_int) (lv:lval): typ traceresult =
  match lv with
  | (Var (vname, vid), offset) ->
     let vinfo_r =
       if vid > 0 then
         fdecls#get_varinfo_by_vid vid
       else
         fdecls#get_varinfo_by_name vname in
     TR.tbind
       ~msg:(eloc __LINE__)
       (fun vinfo -> Ok (type_of_offset fdecls vinfo.vtype offset))
       vinfo_r
  | (Mem x, offset) ->
     TR.tbind
       ~msg:(eloc __LINE__)
       (fun ty ->
         match ty with
         | TPtr (t, _) -> Ok (type_of_offset fdecls t offset)
         | TFun _ as t -> Ok t
         | TBuiltin_va_list _ as t -> Ok t
         | otherTyp ->
            Error [elocm __LINE__; "type_of_lval: " ^ (p2s (lval_to_pretty lv));
                   "encountered non-pointer type: " ^ (p2s (typ_to_pretty otherTyp))])
       (TR.tmap fenv#get_type_unrolled (type_of_exp fdecls x))


and is_field_lval_exp (e:exp) =
  match e with Lval (_,offset) -> is_field_offset offset | _ -> false


(* ignoring attributes for now *)
and type_of_offset
(fdecls:cfundeclarations_int) (t:typ) (offset:offset): typ =
  try
    (match offset with
     | NoOffset -> t
     | Index (_, o) ->
        begin
          match fenv#get_type_unrolled t with
	  | TArray (t, _, _) -> type_of_offset fdecls t o
          (* Memory variables may have an index offset, which is essentially
             the same as the pointer addition on the base type *)
          | t -> type_of_offset fdecls t o
        end
     | Field ((fname, ckey), o) ->
        let ftype = fenv#get_type_unrolled (fenv#get_field_type ckey fname) in
        type_of_offset fdecls ftype o)
  with
  | CCHFailure p ->
     begin
       ch_error_log#add
         "type-of-offset"
         (LBLOCK [
              typ_to_pretty t;
              STR ", ";
              offset_to_pretty offset;
              STR ": ";
              p]);
       raise (CCHFailure p)
     end


let is_signed_type (ik:ikind) =
  match ik with
  | IChar | ISChar | IInt | IShort | ILong | ILongLong -> true
  | _ -> false


let is_unsigned_type (ik:ikind) =
  match ik with
  | IUChar | IUInt | IUShort | IULong | IULongLong -> true
  | _ -> false


let is_character_type (ik:ikind) =
  match ik with
  | IUChar | ISChar | IChar -> true
  | _ -> false


let is_bool_type (ik:ikind) =
  match ik with IBool -> true | _ -> false


let has_const_attribute (t:typ) =
  List.exists
    (fun a ->
      match a with
      | Attr ("const", _) -> true
      | Attr ("pconst", _) -> true
      | _ -> false)
    (get_typ_attributes t)


let has_deref_const_attribute (t: typ) =
  match t with
  | TPtr (tgt, _) -> has_const_attribute tgt
  | _ -> false


let is_char ik =
  match ik with IChar | ISChar | IUChar -> true | _ -> false


let is_int ik =
  match ik with IInt | IUInt -> true | _ -> false


let is_short ik =
  match ik with IShort | IUShort -> true | _ -> false


let is_long ik =
  match ik with ILong | IULong -> true | _ -> false


let is_longlong ik =
  match ik with ILongLong | IULongLong -> true | _ -> false


let rec get_field_offset offset =
  match offset with
  | NoOffset ->
     raise
       (CCHFailure
          (LBLOCK [offset_to_pretty offset; STR " is not a field offset"]))
  | Field ((fname,ckey),NoOffset) -> (fname,ckey)
  | Field (_,offset)
  | Index (_,offset) -> get_field_offset offset


let get_field_lval_exp (e:exp) =
  match e with
  | Lval (_, offset) -> get_field_offset offset
  | _ ->
     raise
       (CCHFailure
          (LBLOCK [STR "Expression is not a field lval: "; exp_to_pretty e]))


let ikind_size_leq (ik1:ikind) (ik2:ikind) : bool =
  (ik1 = ik2) ||
    (is_char ik1
     && (is_char ik2
         || is_short ik2
         || is_int ik2
         || is_long ik2
         || is_longlong ik2))
    || (is_short ik1
        && (is_short ik2
            || is_int ik2
            || is_long ik2
            || is_longlong ik2))
    || (is_int ik1
        && (is_int ik2
            || is_long ik2
            || is_longlong ik2))
    || (is_long ik1
        && (is_long ik2 || is_longlong ik2))
    || (is_longlong ik1 && is_longlong ik2)


(** returns true if c is known to be less than the value ik can represent;
    returns false if not known *)
let const_fits_kind (c:constant) (target_ik:ikind) =
  try
    match c with
    | CInt (i64, cik, _) ->
       ikind_size_leq cik target_ik ||
         (match target_ik with
          | ISChar -> ((Int64.to_int i64) < 128) && (Int64.to_int i64 >= (-128))
          | _ -> ((Int64.to_int i64) < 256  && (Int64.to_int i64 >= 0)))
    | CChr __-> true
    | _ -> false
  with
  | _ -> false


let enum_fits_kind (ename: string) (target_ik:ikind) =
  let einfo = fenv#get_enum ename in
  List.for_all (fun (_, _, e, _) ->
      match e with
      | Const c -> const_fits_kind c target_ik
      | _ -> false) einfo.eitems


let exp_has_repeated_field (e:exp) =
  let rec aux e l =
    let check fname fkey =
      List.exists (fun (fn,fk) -> fname = fn && fkey = fk) l in
    match e with
    | CastE (_, Lval (Var _, Field ((fname, fkey), _)))
    | Lval (Var _, Field ((fname, fkey), _)) -> check fname fkey
    | CastE (_, Lval (Mem e, Field ((fname, fkey),_)))
      | Lval (Mem e, Field ((fname, fkey),_)) ->
       check fname fkey || aux e ((fname,fkey)::l)
    | _ -> false in
  aux e []


(** returns true if x is known to be not zero; returns false if unknown or zero *)
let rec is_not_zero (x:exp) =
  match x with
  | Const (CInt (i64, _,_ )) -> not ((Int64.compare i64 Int64.zero) = 0)
  | SizeOf (TInt _)
    | SizeOf (TPtr _)
    | SizeOf (TFloat _) -> true
  | SizeOf ((TNamed _) as tt) ->
     is_not_zero (SizeOf (fenv#get_type_unrolled tt))
  | _ -> false


(* Concrete machine model for type ranges.

   Type ranges are used in two directions: as facts (e.g., the range of a
   cast expression or of a tainted value in get_num_range and the call
   translator), where a range that is too narrow is unsound, and as safety
   bounds (overflow and cast proof obligations), where a range that is too
   wide is unsound. No fallback model is sound for both, so a missing word
   size is an error. *)
let get_target_machine_sizes (): machine_sizes_t =
  if system_settings#has_wordsize then
    match machine_sizes_of_wordsize system_settings#get_wordsize with
    | Some ms -> ms
    | None ->
       raise
         (CCHFailure
            (LBLOCK [
                 STR "No machine model for wordsize ";
                 INT system_settings#get_wordsize]))
  else
    raise
      (CCHFailure
         (STR "No wordsize specified: type ranges depend on the target machine model"))


(* Check that the machine model used by the parser (CIL) agrees with the
   analyzer's word size: sizeof values folded and struct layouts computed by
   CIL must match the sizes and type ranges used in the analysis. *)
let check_parse_machine_model
      ~(filename: string) ~(sizeof_long: int) ~(sizeof_ptr: int): unit =
  let ms = get_target_machine_sizes () in
  let size (name: string) (x: xpr_t) =
    match get_const x with
    | Some n -> n#toInt
    | None ->
       raise
         (CCHFailure
            (LBLOCK [STR "Machine model has no concrete size for "; STR name])) in
  let a_long = size "long" ms.sizeof_long in
  let a_ptr = size "pointer" ms.sizeof_ptr in
  if sizeof_long = a_long && sizeof_ptr = a_ptr then
    ()
  else
    raise
      (CCHFailure
         (LBLOCK [
              STR filename;
              STR " was parsed with sizeof(long) = ";
              INT sizeof_long;
              STR ", sizeof(void * ) = ";
              INT sizeof_ptr;
              STR ", but the analysis uses wordsize ";
              INT system_settings#get_wordsize;
              STR " (sizeof(long) = ";
              INT a_long;
              STR ", sizeof(void * ) = ";
              INT a_ptr;
              STR "); reparse for the intended target platform"]))


let power_of_two (k: int): numerical_t =
  let two = mkNumerical 2 in
  let rec aux n acc = if n <= 0 then acc else aux (n - 1) (acc#mult two) in
  aux k numerical_one


let get_safe_upperbound (kind:ikind) =
  try
    let md k =
      let ms = get_target_machine_sizes () in
      let mn v = match get_const v with
        | Some num -> num#toInt * 8          (* machine sizes are in bytes *)
        | _ ->
           raise
             (CCHFailure
                (STR "Unexpected condition in get_safe_upperbound")) in
      match k with
      | IInt -> maxval (mn ms.sizeof_int) true
      | IShort -> maxval (mn ms.sizeof_short) true
      | IUInt -> maxval (mn ms.sizeof_int) false
      | IUShort -> maxval (mn ms.sizeof_short) false
      | ILong -> maxval (mn ms.sizeof_long) true
      | ILongLong -> maxval (mn ms.sizeof_longlong) true
      | IULong -> maxval (mn ms.sizeof_long) false
      | IULongLong -> maxval (mn ms.sizeof_longlong) false
      | IUInt128 -> maxval (mn ms.sizeof_int128) false
      | IInt128 -> maxval (mn ms.sizeof_int128) true
      | _ ->
         raise
           (CCHFailure (STR "Unexpected condition in get_safe_upperbound")) in
    match kind with
    | IBool -> numerical_one
    | IChar | ISChar -> maxval 8 true
    | IUChar -> maxval 8 false
    | _ -> md kind
  with
  | CCHFailure p ->
    begin
      ch_error_log#add "safe-upperbound" (STR (ikind_mfts#ts kind));
      raise
        (CCHFailure
           (LBLOCK [
                STR "Error in get_safe_upperbound: ";
                STR (ikind_mfts#ts kind);
                STR ": ";
                p]))
    end
  | _ ->
    begin
      ch_error_log#add "safe-upperbound" (STR (ikind_mfts#ts kind));
      raise
        (CCHFailure
           (LBLOCK [
                STR "Error in get_safe_upperbound: "; STR (ikind_mfts#ts kind)]))
    end


let get_safe_lowerbound (kind:ikind) =
  try
    let md k =
      let ms = get_target_machine_sizes () in
      let mn v = match get_const v with
        | Some num -> num#toInt * 8        (* machine sizes are in bytes *)
        | _ ->
           raise
             (CCHFailure (STR "Unexpected condition in get_safe_lowerbound")) in
      match k with
      | IInt -> minval (mn ms.sizeof_int)
      | IShort -> minval (mn ms.sizeof_short)
      | ILong -> minval (mn ms.sizeof_long)
      | ILongLong -> minval (mn ms.sizeof_longlong)
      | IInt128 -> minval (mn ms.sizeof_int128)
      | _ ->
         raise
           (CCHFailure (STR "Unexpcted condition in get_safe_lowerbound")) in
    match kind with
    | IBool -> numerical_zero
    | IChar | ISChar -> minval 8
    | IUChar -> numerical_zero
    | IInt | IShort -> md kind
    | IUInt | IUShort -> numerical_zero
    | ILong | ILongLong | IInt128 -> md kind
    | IULong | IULongLong | IUInt128 -> numerical_zero
  with
  | CHFailure p ->
     begin
       ch_error_log#add "safe-lowerbound" (STR (ikind_mfts#ts kind));
       raise
         (CCHFailure
            (LBLOCK [
                 STR "Error in get_safe_upperbound: ";
                 STR (ikind_mfts#ts kind);
                 STR ": ";
                 p]))
     end


(** returns true if i is known to be less than the value target_ik can
    represent, according to minimum prescribed widths; returns false otherwise *)
let int_fits_kind (num:numerical_t) (target_ik:ikind) =
  num#leq (get_safe_upperbound target_ik) && num#geq (get_safe_lowerbound target_ik)


(* The integer value of an expression that is a constant (integer,
   character, or enumeration constant, possibly negated or cast), if it is
   representable in every type it is cast to (casts that change the value
   are not modeled); None otherwise. *)
let rec constant_arg_value (e: exp): numerical_t option =
  match e with
  | Const (CInt (i64, ik, _)) ->
     Some (mkNumerical_big (CCHBasicUtil.cint_to_big i64 ik))
  | Const (CChr c) -> Some (mkNumerical (Char.code c))
  | Const (CEnum (e1, _, _)) -> constant_arg_value e1
  | UnOp (Neg, e1, _) -> Option.map (fun v -> v#neg) (constant_arg_value e1)
  | CastE (ty, e1) ->
     (match (constant_arg_value e1, fenv#get_type_unrolled ty) with
      | (Some v, TInt (ik, _)) ->
         if v#geq (get_safe_lowerbound ik) && v#leq (get_safe_upperbound ik)
         then
           Some v
         else
           None
      | _ -> None)
  | _ -> None


(* TODO: determine min/max values for the floating number kinds *)
let float_fits_kind (f:float) (_target_f:fkind) =
  f < float_of_string "3.402823E38"


let get_safe_bit_width (kind:ikind) =
  let ms = get_target_machine_sizes () in
  let mn v = match get_const v with
    | Some num -> num#toInt * 8          (* machine sizes are in bytes *)
    | _ ->
       raise
         (CCHFailure (STR "Unexpected condition in get_safe_bit_width")) in
  match kind with
  | IBool -> 1
  | IChar | ISChar | IUChar -> 8
  | IShort| IUShort -> mn ms.sizeof_short
  | IInt | IUInt -> mn ms.sizeof_int
  | ILong | IULong -> mn ms.sizeof_long
  | ILongLong | IULongLong -> mn ms.sizeof_longlong
  | IInt128 | IUInt128 -> mn ms.sizeof_int128


let get_required_minimum_bit_width (n:int) =
  if n < 8 then 8
  else if n < 16 then 16
  else if n < 32 then 32
  else if n < 64 then 64
  else if n < 128 then 128
  else if n < 256 then 256
  else
    raise
      (CCHFailure
         (LBLOCK [
              STR "Unexpected value in get-required-minimum-bit-width: ";
              INT n]))


let is_safe_int_cast (fromi:ikind) (toi:ikind)	=
  match (fromi,toi) with
  | (IBool, IInt)
  | (IChar, IInt)        (* both signed and unsigned interpretations fit *)
  | (IChar, ILong)
  | (IChar, ILongLong)
  | (ISChar, IInt)
  | (ISChar, IShort)
  | (ISChar, ILong)
  | (IUChar, IUShort)
  | (IUChar, IUInt)
  | (IUChar, IULong)
  | (IUChar, IULongLong)
  | (IUChar, IShort)
  | (IUChar, IInt)
  | (IUChar, ILong)
  | (IUChar, ILongLong)
  | (IInt, ILong)
  | (IInt, ILongLong)
  | (IShort, IInt)
  | (IShort, ILong)
  | (IShort, ILongLong)
  | (ILong, ILongLong)
  | (IUInt, IULong)
  | (IUInt, IULongLong)
  | (IUShort, IUInt)
  | (IUShort, IULong)
  | (IUShort, IULongLong)
  | (IULong, IULongLong) -> true
  | (IUInt128, IUInt128) -> true
  | (IUInt128, _) -> false
  | (IInt128, IUInt128) -> false
  | (IUChar, IUInt128)
    | (IUShort, IUInt128)
    | (IUInt, IUInt128)
    | (IULong, IUInt128)
    | (IULongLong, IUInt128) -> true
  | (IChar, IInt128)
    | (ISChar, IInt128)
    | (IShort, IInt128)
    | (IInt, IInt128)
    | (ILong, IInt128)
    | (ILongLong, IInt128)
    | (IInt128, IInt128) -> true
  | _ -> false


let is_system_struct_name (s: string): bool =
  List.mem s ["FILE"; "__IO_FILE"]


let is_system_struct (t: typ): bool =
    match t with
    | TNamed (s, _) -> is_system_struct_name s
    | tt ->
       match fenv#get_type_unrolled tt with
       | TComp (ckey, _) ->
          let cinfo = fenv#get_comp ckey in
          is_system_struct_name cinfo.cname
       | _ -> false


let is_arithmetic_type (t: typ): bool =
  match fenv#get_type_unrolled t with
  | TInt _ | TEnum _ | TFloat _ -> true
  | _ -> false


let is_integral_type (t:typ) =
  match fenv#get_type_unrolled t with
  | TInt _ -> true
  | _ -> false


let is_unsigned_integral_type (t:typ) =
  match fenv#get_type_unrolled t with
  | TInt (ik,_) -> is_unsigned_type ik
  | _ -> false


let is_char_star_type (t: typ): bool =
  match fenv#get_type_unrolled t with
  | TPtr (TInt (ik, _), _) ->
     (match ik with IChar | IUChar | ISChar -> true | _ -> false)
  | _ -> false


let is_pointer_type (t:typ) =
  match fenv#get_type_unrolled t with
  | TPtr _ -> true
  | _ -> false


let is_string_type (t:typ) =
  let is_char ik =
    match ik with
    | IChar | ISChar | IUChar -> true
    | _ -> false in
  match fenv#get_type_unrolled t with
  | TPtr (TInt (ik, _), _) -> is_char ik
  | _ -> false


let is_void_type (t:typ) =
  match fenv#get_type_unrolled t with
  | TVoid _ -> true
  | _ -> false


let is_array_type (t:typ) =
  match fenv#get_type_unrolled t with
  | TArray _ -> true
  | _ -> false


let is_void_ptr_type (t:typ) =
  match fenv#get_type_unrolled t with
  | TPtr (TVoid _, _) -> true
  | _ -> false


let is_function_type (t:typ) =
  match fenv#get_type_unrolled t with
  | TFun _ -> true
  | _ -> false


let is_struct_type (t:typ) =
  match fenv#get_type_unrolled t with
  | TComp _ -> true
  | _ -> false


let is_float_type  (t:typ) =
  match fenv#get_type_unrolled t with
  | TFloat _ -> true
  | _ -> false


let is_volatile_type (t:typ) =
  List.exists
    (fun a -> match a with Attr ("volatile",_) -> true | _ -> false)
    (get_typ_attributes t)


let rec is_scalar_struct_type (t: typ): bool =
  match fenv#get_type_unrolled t with
  | TComp (ckey, _) ->
     let cinfo = fenv#get_comp ckey in
     List.for_all (fun finfo ->
         match fenv#get_type_unrolled finfo.ftype with
         | TInt _
           | TFloat _
           | TPtr _
           | TVoid _ -> true
         | TComp _ -> is_scalar_struct_type finfo.ftype
         | _ -> false) cinfo.cfields
  | _ -> false


let rec get_scalar_struct_offsets (t: typ): offset list =
  if is_scalar_struct_type t then
    match fenv#get_type_unrolled t with
    | TComp (ckey, _) ->
       let cinfo = fenv#get_comp ckey in
       List.fold_left (fun acc finfo ->
           match fenv#get_type_unrolled finfo.ftype with
           | TInt _
             | TFloat _
             | TPtr _ -> (Field ((finfo.fname, finfo.fckey), NoOffset)) :: acc
           | TComp _ ->
              let suboffsets = get_scalar_struct_offsets finfo.ftype in
              let suboffsets =
                List.map (fun suboffset ->
                    Field ((finfo.fname, finfo.fckey), suboffset))
                  (List.rev suboffsets) in
              suboffsets @ acc
           | _ -> acc) [] cinfo.cfields
    | _ -> []
  else
    raise
      (CCHFailure
         (LBLOCK [
              STR "Type is not a scalar struct: "; typ_to_pretty t]))


let constant_value (c:constant) =
  match c with
  | CInt (i64, ik, _) ->
     num_constant_expr (mkNumerical_big (CCHBasicUtil.cint_to_big i64 ik))
  | _ -> random_constant_expr


let rec size_of_align (fdecls:cfundeclarations_int) (t:typ) =
  match fenv#get_type_unrolled t with
  | TInt (IChar, _)
  | TInt (ISChar, _)
  | TInt (IUChar, _) -> int_constant_expr 1
  | TInt (IBool, _) -> symbolic_sizes.alignof_bool
  | TInt (IUInt,_)
  | TInt (IInt, _) -> symbolic_sizes.alignof_int
  | TInt (IShort, _)
  | TInt (IUShort, _) -> symbolic_sizes.alignof_short
  | TInt (ILong, _)
  | TInt (IULong, _) -> symbolic_sizes.alignof_long
  | TInt (ILongLong, _)
    | TInt (IULongLong, _) -> symbolic_sizes.alignof_longlong
  | TInt (IInt128, _)
    | TInt (IUInt128, _) -> symbolic_sizes.alignof_int128
  | TFloat (FFloat, _) -> symbolic_sizes.alignof_float
  | TFloat (FDouble, _) -> symbolic_sizes.alignof_double
  | TFloat (FLongDouble, _) -> symbolic_sizes.alignof_longdouble
  | TFloat (FComplexFloat, _) -> symbolic_sizes.alignof_complex_float
  | TFloat (FComplexDouble, _) -> symbolic_sizes.alignof_complex_double
  | TFloat (FComplexLongDouble, _) -> symbolic_sizes.alignof_complex_longdouble
  | TVoid _ -> random_constant_expr
  | TPtr _ -> symbolic_sizes.alignof_ptr
  | TArray (et, Some _len, _) -> size_of_align fdecls et
  | TArray _ -> random_constant_expr
  | TFun _ -> symbolic_sizes.alignof_fun
  | TNamed _ -> random_constant_expr
  | TComp _ -> random_constant_expr
  | TEnum _ -> symbolic_sizes.alignof_enum
  | TBuiltin_va_list _ -> random_constant_expr


let rec exp_value (fdecls: cfundeclarations_int) (x: exp): xpr_t option =
  match x with
  | Const c -> Some (constant_value c)
  | Lval _ -> None
  | SizeOf t -> Some (size_of_type fdecls t)
  | SizeOfE exp ->
     TR.tfold
       ~ok:(fun ty -> Some (size_of_type fdecls ty))
       ~error:(fun e ->
         begin
           log_error_result
             ~tag:"exp_value"
             ~msg:fdecls#functionname
             __FILE__ __LINE__
             [(String.concat "; " e); "e: " ^ (p2s (exp_to_pretty x))];
           None
         end)
       (type_of_exp fdecls exp)
  | SizeOfStr s ->
     let (_,_,len) = mk_constantstring s in Some (int_constant_expr len)
  | AlignOf t -> Some (size_of_align fdecls t)
  | AlignOfE exp ->
     TR.tfold
       ~ok:(fun ty -> Some (size_of_align fdecls ty))
       ~error:(fun e ->
         begin
           log_error_result
             ~tag:"exp_value"
             ~msg:fdecls#functionname
             __FILE__ __LINE__
             [(String.concat "; " e); "e: " ^ (p2s (exp_to_pretty x))];
           None
         end)
       (type_of_exp fdecls exp)
  | UnOp _ -> None
  | BinOp (op, x1, x2, _) -> binop_value fdecls op x1 x2
  | Question _ -> None
  | CastE (_, x1) -> exp_value fdecls x1
  | AddrOf _ -> None
  | AddrOfLabel _ -> None
  | StartOf _ -> None
  | FnApp _ -> None
  | CnApp _ -> None


and binop_value
(fdecls: cfundeclarations_int) (op: binop) (e1: exp) (e2: exp): xpr_t option =
  match (exp_value fdecls e1), (exp_value fdecls e2) with
  | Some x1, Some x2 ->
     (match op with
      | PlusA ->  Some (XOp (XPlus, [x1; x2]))
      | Mult -> Some (XOp (XMult, [x1; x2]))
      | Div -> Some (XOp (XDiv, [x1; x2]))
      | _ -> None)
  | _ -> None


and size_of_type (fdecls:cfundeclarations_int) (t:typ) =
  let machine_sizes = fenv#get_machine_sizes in
  let t = fenv#get_type_unrolled t in
  let size = match t with
  | TInt (IChar, _)
  | TInt (ISChar, _)
  | TInt (IUChar, _) -> int_constant_expr 1
  | TInt (IBool, _) -> machine_sizes.sizeof_bool
  | TInt (IUInt,_)
  | TInt (IInt, _) -> machine_sizes.sizeof_int
  | TInt (IShort, _)
  | TInt (IUShort, _) -> machine_sizes.sizeof_short
  | TInt (ILong, _)
  | TInt (IULong, _) -> machine_sizes.sizeof_long
  | TInt (ILongLong, _)
    | TInt (IULongLong, _) -> machine_sizes.sizeof_longlong
  | TInt (IInt128, _)
    | TInt (IUInt128, _) -> machine_sizes.sizeof_int128
  | TFloat (FFloat, _) -> machine_sizes.sizeof_float
  | TFloat (FDouble, _) -> machine_sizes.sizeof_double
  | TFloat (FLongDouble, _) -> machine_sizes.sizeof_longdouble
  | TFloat (FComplexFloat, _) -> machine_sizes.sizeof_complex_float
  | TFloat (FComplexDouble, _) -> machine_sizes.sizeof_complex_double
  | TFloat (FComplexLongDouble, _) -> machine_sizes.sizeof_complex_longdouble
  | TVoid _ -> machine_sizes.sizeof_void
  | TPtr _ -> machine_sizes.sizeof_ptr
  | TArray (et,Some len, _) ->
     (match exp_value fdecls len with
      | Some x -> XOp (XMult, [x; size_of_type fdecls et])
      | _ -> random_constant_expr)
  | TArray _ -> random_constant_expr
  | TFun _ -> machine_sizes.sizeof_fun
  | TNamed _ -> byte_size_of_typ fenv t
  | TComp _ -> byte_size_of_typ  fenv t
  | TEnum _ -> machine_sizes.sizeof_enum
  | TBuiltin_va_list _ -> random_constant_expr in
  simplify_xpr size


and range_of_type (fdecls:cfundeclarations_int) (t:typ) =
  try
    let max_bits = 64 in
    match fenv#get_type_unrolled t with
    | TInt (ik, _) ->
       let bytes = size_of_type fdecls t in
       let signed = is_signed_type ik in
       begin
         match bytes with
         | XConst (IntConst n) -> get_type_range (8 * n#toInt) signed
         | _ -> get_type_range max_bits signed
       end
    | TEnum (ename, _) ->
       range_of_type fdecls (TInt ((fenv#get_enum ename).ekind, []))
    | TPtr _
      | TFun _
      | TArray _ -> get_type_range system_settings#get_wordsize false
    | t ->
       raise
         (CCHFailure
            (LBLOCK [
                 STR "Unexpected query for type range for "; typ_to_pretty t]))
  with
    _ ->
    begin
      ch_error_log#add "range-of-type"  (typ_to_pretty t);
      raise
        (CCHFailure
           (LBLOCK [STR "Error in range_of_type with "; typ_to_pretty t]))
    end


let size_of_exp_type (fdecls: cfundeclarations_int) (e: exp): xpr_t =
  TR.tfold
    ~ok:(size_of_type fdecls)
    ~error:(fun err ->
      begin
        log_error_result
          ~tag:"size_of_exp_type"
          ~msg:fdecls#functionname
          __FILE__ __LINE__
          [(String.concat "; " err); "x: " ^ (p2s (exp_to_pretty e))];
        random_constant_expr
      end)
    (type_of_exp fdecls e)


let max_size_of_align (_t:typ) = 64


let rec max_exp_value (fdecls: cfundeclarations_int) (e: exp): xpr_t option =
  match e with
  | Const c -> Some (constant_value c)
  | Lval _ -> None
  | SizeOf t -> max_size_of_type fdecls t
  | SizeOfE exp ->
     TR.tfold
       ~ok:(max_size_of_type fdecls)
       ~error:(fun err ->
         begin
           log_error_result
             ~tag:"max_exp_value"
             ~msg:fdecls#functionname
             __FILE__ __LINE__
             [(String.concat "; " err); "exp: " ^ (p2s (exp_to_pretty exp))];
           None
         end)
       (type_of_exp fdecls exp)
  | SizeOfStr s ->
     let (_, _, len) = mk_constantstring s in Some (int_constant_expr len)
  | AlignOf t -> Some (int_constant_expr (max_size_of_align  t))
  | AlignOfE exp ->
     TR.tfold
       ~ok:(fun ty -> Some (int_constant_expr (max_size_of_align ty)))
       ~error:(fun err ->
         begin
           log_error_result
             ~tag:"max_exp_value"
             ~msg:fdecls#functionname
             __FILE__ __LINE__
             [(String.concat "; " err); "exp: " ^ (p2s (exp_to_pretty exp))];
           None
         end)
       (type_of_exp fdecls exp)
  | UnOp _ -> None
  | BinOp (op, x1, x2,_ ) -> max_binop_value fdecls op x1 x2
  | Question _ -> None
  | CastE (_, x1) -> max_exp_value fdecls x1
  | AddrOf _ -> None
  | AddrOfLabel _ -> None
  | StartOf _ -> None
  | FnApp _ -> None
  | CnApp _ -> None


and max_binop_value
(fdecls: cfundeclarations_int) (op: binop) (e1: exp) (e2: exp): xpr_t option =
  match (max_exp_value fdecls e1), (max_exp_value fdecls e2) with
  | Some x1, Some x2 ->
     (match op with
      | PlusA -> Some (XOp (XPlus, [x1; x2]))
      | Mult -> Some (XOp (XMult, [x1; x2]))
      | Div -> Some (XOp (XDiv, [x1; x2]))
      | _ -> None)
  | _ -> None


and max_size_of_type (fdecls: cfundeclarations_int) (t:typ): xpr_t option =
  match fenv#get_type_unrolled t with
  | TInt (IChar, _)
  | TInt (ISChar, _)
  | TInt (IUChar, _) -> Some (int_constant_expr 1)
  | TInt _ -> Some (int_constant_expr max_sizes.sizeof_int)
  | TFloat _ -> Some (int_constant_expr max_sizes.sizeof_float)
  | TVoid _ -> Some (int_constant_expr max_sizes.sizeof_void)
  | TPtr _ -> Some (int_constant_expr max_sizes.sizeof_ptr)
  | TArray (et,Some len, _) ->
     (match (max_exp_value fdecls len), (max_size_of_type fdecls et) with
      | Some x1, Some x2 -> Some (XOp (XMult, [x1; x2]))
      | _ -> None)
  | TArray _ -> None
  | TFun _ -> Some (int_constant_expr max_sizes.sizeof_fun)
  | TNamed _ -> None
  | TComp _ -> None
  | TEnum _ -> Some (int_constant_expr max_sizes.sizeof_enum)
  | TBuiltin_va_list _ -> None


let max_size_of_exp_type (fdecls: cfundeclarations_int) (e: exp): xpr_t option =
  TR.tfold
    ~ok:(max_size_of_type fdecls)
    ~error:(fun err ->
      begin
        log_error_result
          ~tag:"max_size_of_exp_type"
          __FILE__ __LINE__
          [(String.concat "; " err); "e: " ^ (p2s (exp_to_pretty e))];
        None
      end)
    (type_of_exp fdecls e)


let byte_offset_of_field (_fdecls:cfundeclarations_int) (_f:fieldinfo) =
  random_constant_expr


let get_pointer_expr_target_type
      (fdecls: cfundeclarations_int) (e: exp): typ traceresult =
  TR.tbind
    ~msg:((elocm __LINE__) ^ ": get_pointer_expr_target_type")
    (fun ty ->
      match fenv#get_type_unrolled ty with
      | TPtr (t, _) -> Ok t
      | _ ->
         Error [(elocm __LINE__);
                "Expected pointer type; found: " ^ (p2s (typ_to_pretty ty));
                "e: " ^ (p2s (exp_to_pretty e))])
    (type_of_exp fdecls e)
