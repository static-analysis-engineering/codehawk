(* =============================================================================
   CodeHawk C Analyzer
   Author: Henny Sipma
   ------------------------------------------------------------------------------
   The MIT License (MIT)

   Copyright (c) 2005-2019 Kestrel Technology LLC
   Copyright (c) 2020-2024 Henny B. Sipma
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
open CHNumerical
open CHPretty

(* chutil *)
open CHLogger
open CHPrettyUtil

(* xprlib *)
open XprTypes
open XprToPretty

(* cchlib *)
open CCHBasicTypes
open CCHTypesToPretty
open CCHTypesUtil
open CCHUtilities

(* cchpre *)
open CCHMemoryBase
open CCHPOPredicate
open CCHPreTypes
open CCHProofObligation

(* cchanalyze *)
open CCHAnalysisTypes

let cd = CCHDictionary.cdictionary

let x2p = xpr_formatter#pr_expr
let p2s = pretty_to_string
let x2s x = p2s (x2p x)

(* The difficulty in delegating initialized-range is that it is hard to check
   that the pointed to string or array has not been changed within the function
   (due to potential aliasing *)


let is_initialized_range sym = sym#getBaseName = "initialized-range"


let get_initialized_range_len sym =
  if is_initialized_range sym then
    match sym#getAttributes with
    | [fname; irlen] ->
       (try
          Some (fname, mkNumericalFromString irlen)
        with
        | Failure _ ->
           raise
             (CCHFailure
                (LBLOCK [
                     STR "get_initialized_range: int_of_string on ";
                     STR irlen;
                     STR "(";
                     STR fname;
                     STR ")"])))
    | _ -> None
  else
    None


class initialized_range_checker_t
        (poq: po_query_int)
        (e1: exp)
        (e2: exp)
        (invs1: invariant_int list)
        (invs2: invariant_int list) =
object (self)

  method private memref_to_string (memref: memory_reference_int) =
    "memory base: " ^ (p2s (memory_base_to_pretty memref#get_base))

  method private unsigned_length_conflict =
    match e2 with
    | CastE (t, _) when is_unsigned_integral_type t ->
       let _ =
         poq#set_diagnostic_arg
           4 ("value is cast to unsigned: " ^  (p2s (typ_to_pretty t))) in
       List.fold_left (fun acc inv2 ->
           match acc with
           | Some _ -> acc
           | _ ->
              (* A violation requires the value to be negative on every
                 execution (upper bound negative); a negative lower bound
                 need not be attained. *)
              match (inv2#lower_bound_xpr, inv2#upper_bound_xpr) with
              | (_, Some (XConst (IntConst n))) when n#lt numerical_zero ->
                 let deps = DLocal ([inv2#index]) in
                 let msg =
                   Printf.sprintf
                     ("negative value (upper bound: %s) is cast to a large "
                        ^^ "positive value when cast to %s")
                     n#toString
                     (p2s (typ_to_pretty t)) in
                 Some (deps, msg)
              | (Some (XConst (IntConst n)), _) when n#lt numerical_zero ->
                 begin
                   poq#set_diagnostic_arg
                     2 ("value may be negative (lower bound: " ^ n#toString
                        ^ ") and then cast to a large positive value");
                   None
                 end
              | _ -> None)  None invs2
    | _ -> None

  method private get_initialization_length_from_memory_variable (vinfo: varinfo) =
    let memvar =
      poq#env#mk_stack_memory_variable vinfo NoOffset vinfo.vtype SYM_VAR_TYPE in
    let varinvs = poq#get_var_invariants memvar in
    let _ =
      log_diagnostics_result
        ~tag:"get_initialization_length_from_memory_variable"
        __FILE__ __LINE__
        ["vinfo: " ^ vinfo.vname;
         "memvar: " ^ (p2s memvar#toPretty);
         "memvar-invariants: " ^
           (String.concat ", " (List.map (fun inv -> p2s inv#toPretty) varinvs))] in
    List.fold_left (fun acc inv ->
        match acc with
        | Some _ -> acc
        | _ ->
           match inv#get_fact with
           | NonRelationalFact(_, FInitializedSet [sym])
                when is_initialized_range sym ->
              begin
                match get_initialized_range_len sym with
                | Some (irname, irlen) ->
                   let deps = DLocal [inv#index] in
                   Some (deps, irname, irlen)
                | _ -> None
              end
           | _ -> None) None varinvs

  method private get_initialization_length (vinfo: varinfo) =
    let vinfovalues = poq#get_vinfo_offset_values vinfo in
    let _ =
      log_diagnostics_result
        ~tag:"get_initialization_length"
        ~msg:poq#env#get_functionname
        __FILE__ __LINE__
        ["vinfo: " ^ vinfo.vname;
         "vinfo-values: " ^
           (String.concat ", "
              (List.map (fun (inv, offset) ->
                   "(" ^ (p2s inv#toPretty) ^ ", " ^ (p2s (offset_to_pretty offset)))
                 vinfovalues))] in
    (* vinfovalues may hold only element or field values (address-taken
       array or struct); the initialization length is then looked up on the
       memory variable of the whole object. *)
    let fromvalues =
       List.fold_left (fun acc (inv, offset) ->
           match acc with
           | Some _ -> acc
           | _ ->
              match offset with
              | Field _ | Index _ -> None
              | NoOffset ->
                 match inv#get_fact with
                 | NonRelationalFact(_,FInitializedSet [sym])
                      when is_initialized_range sym ->
                    begin
                      match get_initialized_range_len sym with
                      | Some (irname, irlen) ->
                         let deps = DLocal [inv#index] in
                         Some (deps, irname,irlen)
                      | _ -> None
                    end
                 | _ -> None) None vinfovalues in
    match fromvalues with
    | Some _ -> fromvalues
    | None -> self#get_initialization_length_from_memory_variable vinfo

  (* An initialized range requires every byte to have been written, including
     padding bytes: padding takes unspecified values when a member is stored
     (C11 6.2.6.1p6), and may be a "wobbly" (indeterminate) representation
     (WG14 DR 451).
     A value stored in an element initializes all of its bytes only if its
     type has no padding bytes: integer, enum and pointer types, and floating
     types other than long double (x87 extended precision: 10 of 12/16 bytes).
     Struct, union and array element types are excluded. *)
  method private store_writes_all_bytes (ty: typ) =
    match CCHFileEnvironment.file_environment#get_type_unrolled ty with
    | TInt _ | TEnum _ | TPtr _ -> true
    | TFloat ((FFloat | FDouble | FComplexFloat | FComplexDouble), _) -> true
    | _ -> false

  (* A type without padding bytes: a type whose stores write all bytes, an
     array of such a type, or a struct without bit-fields whose fields have
     no padding and whose field sizes add up to the size of the struct
     (fields do not overlap, so then there are no padding bytes). Unions are
     excluded: a store to a member leaves the bytes that do not belong to
     that member unspecified (C11 6.2.6.1p7). *)
  method private has_no_padding (ty: typ) =
    let fenv = CCHFileEnvironment.file_environment in
    let constsize t =
      match size_of_type poq#fenv t with
      | XConst (IntConst n) -> Some n
      | _ -> None in
    self#store_writes_all_bytes ty
    || (match fenv#get_type_unrolled ty with
        | TArray (elemty, _, _) -> self#has_no_padding elemty
        | TComp (ckey, _) ->
           let cinfo = fenv#get_comp ckey in
           cinfo.cstruct
           && List.for_all (fun f ->
                  f.fbitfield = None && self#has_no_padding f.ftype)
                cinfo.cfields
           && (let sizes = List.map (fun f -> constsize f.ftype) cinfo.cfields in
               match constsize ty with
               | Some total when List.for_all Option.is_some sizes ->
                  let sum =
                    List.fold_left (fun acc s ->
                        match s with
                        | Some n -> acc#add n
                        | None -> acc) numerical_zero sizes in
                  sum#equal total
               | _ -> false)
        | _ -> false)

  (* An initialization of the whole object (memset, memcpy, read, ...) covers
     its padding bytes, but a later store to a member or element makes the
     padding bytes unspecified again (C11 6.2.6.1p6).
     A store to a part of the object is recorded as an initialized-set fact
     (assignedAt) on the memory variable of that part; other writes (through
     an unknown pointer, type-inconsistent, by a library call) abstract the
     object and remove the initialization fact itself. The order of the
     initialization and the stores is not known here, so the whole-object
     initialization is used only if the type has no padding bytes, or no part
     of the object has an initialized-set fact other than an initialized
     range (the byte values that memset gives the parts are not stores).
     Offset [0] of a struct variable is the struct itself. *)
  method private whole_initialization_stands (vinfo: varinfo) =
    let is_struct =
      match CCHFileEnvironment.file_environment#get_type_unrolled vinfo.vtype with
      | TComp _ -> true
      | _ -> false in
    let is_part (offset: offset) =
      match offset with
      | NoOffset -> false
      | Index (Const (CInt (i64, _, _)), NoOffset) when is_struct ->
         not (Int64.equal i64 Int64.zero)
      | _ -> true in
    let is_store (inv: invariant_int) =
      match inv#get_fact with
      | NonRelationalFact (_, FInitializedSet syms) ->
         List.exists (fun sym -> not (is_initialized_range sym)) syms
      | _ -> false in
    self#has_no_padding vinfo.vtype
    || (let stores =
          List.filter (fun (inv, offset) -> is_part offset && is_store inv)
            (poq#get_vinfo_offset_values vinfo) in
        match stores with
        | [] -> true
        | _ ->
           begin
             poq#set_diagnostic
               ("stores to parts of " ^ vinfo.vname ^ ": "
                ^ (String.concat
                     ", "
                     (List.map (fun (inv, offset) ->
                          (p2s (offset_to_pretty offset))
                          ^ " (" ^ (p2s inv#toPretty) ^ ")") stores)));
             false
           end)

  method private get_element_initializations (vinfo: varinfo) =
    let vinfovalues = poq#get_vinfo_offset_values vinfo in
    List.fold_left (fun (deps, acc) (inv, offset) ->
        match offset with
        | Index (Const (CInt (i64, _, _)), NoOffset) ->
           begin
             match inv#expr with
             | Some x ->
                let n = mkNumericalFromInt64 i64 in
                let deps = join_dependencies (DLocal [inv#index]) deps in
                (deps,(n, x) :: acc)
             | _ -> (deps, acc)
           end
        | _ -> (deps, acc)) (DLocal [],[]) vinfovalues

  method private check_elementinits l (len: numerical_t) =
    if len#gt (mkNumerical 50) then
      None
    else
      if List.length l < len#toInt then
        None
      else
        let lst = List.sort (fun (n1, _x) (n2, _x) -> n1#compare n2) l in
        let result =
          List.fold_left (fun acc (n, x) ->
              match acc with
              | None -> None
              | Some (r, prev) ->
                 if (prev#add numerical_one)#equal n then
                   Some ((n,x)::r, n)
                 else
                   None) (Some ([], mkNumerical (-1))) lst in
        match result with
        | Some (l, n) when n#geq (len#sub numerical_one) ->
           Some
             (String.concat
                ","
                (List.map
                   (fun (n,x) -> "(" ^ n#toString ^ ": " ^ (x2s x) ^ ")")
                   (List.rev l)))
        | _ -> None


  (* ----------------------------- safe ------------------------------------- *)

  method private var1_implies_safe (inv1index: int) v1 =
    let deps1 = DLocal [inv1index] in
    if poq#env#is_memory_address v1 then
      let memref = poq#env#get_memory_reference v1 in
      let _ =
        poq#set_diagnostic_arg
          1 ("memory variable: " ^ (self#memref_to_string memref)) in
      match memref#get_base with
      | CStringLiteral _ ->
         begin
           match e2 with
           | CnApp ("ntp", [Some x], _)
             | CastE (_, CnApp ("ntp", [Some x], _))
                when (cd#index_exp e1) = (cd#index_exp x) ->
              let deps = DLocal [inv1index] in
              let msg  = "string literal is initialized up to null terminator" in
              Some (deps, msg)
           | _ ->
              begin
                poq#set_diagnostic ("unusual bounds expression for string literal");
                None
              end
         end
      | CStackAddress stackvar when poq#env#is_local_variable stackvar ->
         let (vinfo,offset) = poq#env#get_local_variable stackvar in
         begin
           match (vinfo.vtype, offset) with
           | (TArray (elemty, Some (Const (CInt (len64,_,_))),_),NoOffset) ->
              let arraylen = mkNumericalFromInt64 len64 in
              (* The initialization length irlen is a number of bytes
                 (memset, memcpy, read, ...); it is compared with the size of
                 the array in bytes. Without a constant element size there is
                 no proof from irlen. *)
              let elemsize =
                match size_of_type poq#fenv elemty with
                | XConst (IntConst n) -> Some n
                | _ -> None in
              let covers (nelems: numerical_t) (irlen: numerical_t) =
                match elemsize with
                | Some n -> irlen#geq (nelems#mult n)
                | None -> false in
              begin
                match self#get_initialization_length vinfo with
                | Some (deps, irname, irlen)
                     when covers arraylen irlen
                          && self#whole_initialization_stands vinfo ->
                   let deps = join_dependencies deps1 deps in
                   let msg =
                     Printf.sprintf
                       "initialized by %s with %s bytes" irname irlen#toString in
                   Some (deps, msg)
                | Some (deps, irname, irlen)
                     when covers (arraylen#sub numerical_one) irlen ->
                   let (edeps, elementinits) =
                     self#get_element_initializations vinfo in
                   if not (self#store_writes_all_bytes elemty) then
                     let argmsg =
                       Printf.sprintf
                         ("stack array with length %s; initialization by %s "
                          ^^ "with length: %s; element type %s may have "
                          ^^ "padding bytes not written by an element store")
                         arraylen#toString
                         irname
                         irlen#toString
                         (p2s (typ_to_pretty elemty)) in
                     begin
                       poq#set_diagnostic_arg 1 argmsg;
                       None
                     end
                   else if List.exists (fun (n, _x) ->
                          n#equal (arraylen#sub numerical_one)) elementinits then
                     let (n, x) =
                       List.find (fun (n, _x) ->
                           n#equal (arraylen#sub numerical_one)) elementinits in
                     let deps = join_dependencies deps edeps in
                     let msg =
                       Printf.sprintf
                         ("initialized by %s with %s bytes; element %s "
                          ^^ "was separately initialized with %s")
                         irname
                         irlen#toString
                         n#toString
                         (x2s x) in
                     Some (deps, msg)
                   else
                     let argmsg =
                       Printf.sprintf
                         ("stack array with length %s; initialization by %s "
                          ^^ "with length: %s; no initialization found for the "
                          ^^ "last element")
                         arraylen#toString
                         irname
                         irlen#toString in
                     begin
                       poq#set_diagnostic_arg 1 argmsg;
                       None
                     end

                | Some (_, irname, irlen) ->
                   let argmsg =
                     Printf.sprintf
                       ("stack array with length %s; initialization by %s "
                        ^^ "with length %s")
                       arraylen#toString
                       irname
                       irlen#toString in
                   begin
                     poq#set_diagnostic_arg 1 argmsg;
                     None
                   end
                | _ when not (self#store_writes_all_bytes elemty) ->
                   let argmsg =
                     Printf.sprintf
                       ("stack array with length %s; element type %s may have "
                        ^^ "padding bytes not written by element stores")
                       arraylen#toString
                       (p2s (typ_to_pretty elemty)) in
                   begin
                     poq#set_diagnostic_arg 1 argmsg;
                     None
                   end
                | _ ->
                   let (deps,elementinits) =
                     self#get_element_initializations vinfo in
                   match self#check_elementinits elementinits arraylen with
                   | Some s ->
                      let msg =
                        Printf.sprintf
                          ("stack array with length %s has been fully initialized "
                           ^^ " with values: %s")
                          arraylen#toString
                          s in
                      Some (deps, msg)
                   | _ ->
                      let p =
                        String.concat
                          ", "
                          (List.map (fun (n,x)  ->
                               "(" ^ n#toString ^ ": " ^ (x2s x) ^ ")")
                             elementinits) in
                      let argmsg =
                        Printf.sprintf
                          "stack array with length %s and known element values: %s"
                          arraylen#toString
                          p in
                      begin
                        poq#set_diagnostic_arg 1 argmsg;
                        None
                      end
              end
           (* A stack variable that is not an array (struct, union, scalar):
              safe if an initialization of the whole object (memset, memcpy,
              read, ...) covers all of its bytes, sizeof(T), padding included.
              Member stores do not count, since they leave padding bytes
              unspecified (C11 6.2.6.1p6). As for arrays, the range itself is
              bounded by a separate ptr-upper-bound obligation. *)
           | (ty, NoOffset) when not (is_array_type ty) ->
              let tysize =
                match size_of_type poq#fenv ty with
                | XConst (IntConst n) -> Some n
                | _ -> None in
              begin
                match (tysize, self#get_initialization_length vinfo) with
                | (Some n, Some (deps, irname, irlen))
                     when irlen#geq n
                          && self#whole_initialization_stands vinfo ->
                   let deps = join_dependencies deps1 deps in
                   let msg =
                     Printf.sprintf
                       "%s (%s bytes) initialized by %s with %s bytes"
                       vinfo.vname
                       n#toString
                       irname
                       irlen#toString in
                   Some (deps, msg)
                | (Some n, Some (_, irname, irlen)) when irlen#geq n ->
                   begin
                     poq#set_diagnostic_arg
                       1
                       (Printf.sprintf
                          ("stack variable %s (%s bytes) initialized by %s "
                           ^^ "with %s bytes, but a member was stored and the "
                           ^^ "type may have padding bytes (unspecified after a "
                           ^^ "member store)")
                          vinfo.vname
                          n#toString
                          irname
                          irlen#toString);
                     None
                   end
                | (Some n, Some (_, irname, irlen)) ->
                   begin
                     poq#set_diagnostic_arg
                       1
                       (Printf.sprintf
                          ("stack variable %s (%s bytes); initialization by "
                           ^^ "%s with length %s")
                          vinfo.vname
                          n#toString
                          irname
                          irlen#toString);
                     None
                   end
                | _ ->
                   begin
                     poq#set_diagnostic_arg
                       1 ("address of stack variable: " ^ vinfo.vname);
                     None
                   end
              end
           | _ ->
              begin
                poq#set_diagnostic_arg
                  1 ("address of stack variable: " ^ vinfo.vname);
                None
              end
         end
      | _ -> None
    else
      None

  method private xpr1_implies_safe (inv1index: int) (x1: xpr_t) =
    match x1 with
    | XVar v1 -> self#var1_implies_safe inv1index v1
    | _ -> None

  method private inv1_implies_safe (inv1: invariant_int) =
    match inv1#expr with
    | Some x -> self#xpr1_implies_safe inv1#index x
    | _ -> None

  (* The length may be negative (and then cast to a large positive value):
     no safety proof is attempted, since the numerical value of the length
     is the uncast value. *)
  method private unsigned_length_may_be_negative =
    match e2 with
    | CastE (t, _) when is_unsigned_integral_type t ->
       List.exists (fun inv2 ->
           match inv2#lower_bound_xpr with
           | Some (XConst (IntConst n)) -> n#lt numerical_zero
           | _ -> false) invs2
    | _ -> false

  method check_safe =
    match self#unsigned_length_conflict with
    | Some _ -> false
    | _ when self#unsigned_length_may_be_negative -> false
    | _ ->
       match invs1 with
       | [] -> false
       | _ ->
          List.fold_left (fun acc inv1  ->
              acc ||
                match self#inv1_implies_safe inv1 with
                | Some (deps,msg) ->
                   begin
                     poq#record_safe_result deps msg;
                     true
                   end
                | _ -> false) false invs1

  (* ----------------------- violation -------------------------------------- *)
  method check_violation =
    match self#unsigned_length_conflict with
    | Some (deps,msg) ->
       begin
         poq#record_violation_result deps msg;
         true
       end
    | _ -> false

  (* ----------------------- delegation ------------------------------------- *)

  method private inv_implies_delegation (inv: invariant_int) =
    let r = None in
    let r =
      match r with
      | Some _ -> r
      | _ ->
         match inv#expr with
         | Some (XVar v) when
                poq#env#is_mut_memory_address v || poq#env#is_ref_memory_address v ->
            begin
              (match poq#x2api (XVar v) with
               | Some a1 when poq#is_api_expression (XVar v) ->
                  (match e2 with
                   | CnApp ("ntp", [Some len], xx)
                     | CastE (_, CnApp ("ntp", [Some len], xx))
                        when (cd#index_exp e1) = (cd#index_exp len) ->
                      let a2 = CnApp ("ntp", [Some a1], xx) in
                      let pred = PInitializedRange (a1, a2) in
                      let deps = DEnvC ([inv#index], [ApiAssumption pred]) in
                      let msg =
                        "exclusive reference " ^ (p2s v#toPretty)
                        ^ "; condition " ^ (p2s (po_predicate_to_pretty pred))
                        ^ " delegated to the api" in
                      Some (deps, msg)
                   | _ -> None)
               | _ ->
                  begin
                    poq#set_diagnostic ("exclusive reference: " ^ (p2s v#toPretty));
                    None
                  end)
            end
         | _ -> None in
    r

  method check_delegation =
    match invs1 with
    | [] -> false
    | _ ->
       List.fold_left (fun acc inv ->
           acc ||
             (match self#inv_implies_delegation inv with
              | Some (deps, msg) ->
                 begin
                   poq#record_safe_result deps msg;
                   true
                 end
              | _ -> false)) false invs1
end


let check_initialized_range (poq: po_query_int) (e1: exp) (e2: exp) =
  let invs1 = poq#get_invariants 1 in
  let invs2 = poq#get_invariants 2 in
  let _ = poq#set_diagnostic_invariants 1 in
  let _ = poq#set_diagnostic_invariants 2 in
  let _ =
    poq#set_key_diagnostic
      "DomainRef:initialized-range" "ability to track ranges of memory" in
  let checker = new initialized_range_checker_t poq e1 e2 invs1 invs2 in
  checker#check_safe || checker#check_violation || checker#check_delegation


(* The length is min(a, b) with b = ntp(e1) + 1, e.g., the number of bytes
   read by strncpy from its source (C11 7.24.2.4p2). The range is initialized
   if the first a bytes are initialized, or if the bytes up to the null
   terminator are initialized (the null terminator itself is initialized).
   No violation is reported. Delegation, as for ntp lengths, is limited to
   exclusive references, with the condition delegated with its min length. *)
let check_initialized_range_min
      (poq: po_query_int) (e1: exp) (a: exp) (b: exp) =
  let (ia, _) = initialized_range_min_indices in
  let invs1 = poq#get_invariants 1 in
  let invsa = poq#get_invariants ia in
  let _ = poq#set_diagnostic_invariants 1 in
  let _ = poq#set_diagnostic_invariants ia in
  let _ =
    poq#set_key_diagnostic
      "DomainRef:initialized-range" "ability to track ranges of memory" in
  let ntp1 = CnApp ("ntp", [Some e1], TInt (IInt, [])) in
  let checker_a = new initialized_range_checker_t poq e1 a invs1 invsa in
  let ntp_alternative () =
    is_ntp_successor e1 b
    && (let checker_b = new initialized_range_checker_t poq e1 ntp1 invs1 [] in
        checker_b#check_safe) in
  let delegation () =
    is_ntp_successor e1 b
    && List.exists (fun inv ->
           match inv#expr with
           | Some (XVar v) when
                  poq#env#is_mut_memory_address v
                  || poq#env#is_ref_memory_address v ->
              (match poq#x2api (XVar v) with
               | Some a1 when poq#is_api_expression (XVar v) ->
                  let a2s =
                    List.fold_left (fun acc inva ->
                        match inva#expr with
                        | Some x ->
                           (match poq#x2api x with
                            | Some a2 -> (inva#index, a2) :: acc
                            | _ -> acc)
                        | _ -> acc) [] invsa in
                  let a2s =
                    match (a2s, a) with
                    | ([], Const (CInt _)) -> [(-1, a)]
                    | _ -> a2s in
                  List.exists (fun (ia2, a2) ->
                      let ntpa1 =
                        BinOp
                          (PlusA,
                           CnApp ("ntp", [Some a1], TInt (IInt, [])),
                           Const (CInt (Int64.one, IInt, None)),
                           TInt (IInt, [])) in
                      let len =
                        CnApp ("min", [Some a2; Some ntpa1], TInt (IInt, [])) in
                      let pred = PInitializedRange (a1, len) in
                      let invindices =
                        if ia2 < 0 then [inv#index] else [inv#index; ia2] in
                      let deps = DEnvC (invindices, [ApiAssumption pred]) in
                      let msg =
                        "exclusive reference " ^ (p2s v#toPretty)
                        ^ "; condition " ^ (p2s (po_predicate_to_pretty pred))
                        ^ " delegated to the api" in
                      begin
                        poq#record_safe_result deps msg;
                        true
                      end) a2s
               | _ -> false)
           | _ -> false) invs1 in
  checker_a#check_safe || ntp_alternative () || delegation ()
