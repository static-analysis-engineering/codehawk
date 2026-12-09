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
open CHCommon
open CHNumerical
open CHPretty

(* chutil *)
open CHLogger
open CHFormatStringParser
open CHTraceResult
open CHUtil

(* cchlib *)
open CCHArithmeticConversion
open CCHBasicTypes
open CCHContext
open CCHDictionary
open CCHExternalPredicate
open CCHFileContract
open CCHFunctionSummary
open CCHLibTypes
open CCHTypesCompare
open CCHTypesToPretty
open CCHTypesUtil
open CCHUtilities


(* cchpre *)
open CCHAssignDictionary
open CCHPOPredicate
open CCHProofScaffolding
open CCHPreTypes

let cd = CCHDictionary.cdictionary
let fenv = CCHFileEnvironment.file_environment

module H = Hashtbl
module TR = CHTraceResult


let p2s = CHPrettyUtil.pretty_to_string

(*
let eloc (line: int): string = __FILE__ ^ ":" ^ (string_of_int line)
let elocm (line: int): string = (eloc line) ^ ": "
 *)


let createppos = ref true

let set_create_ppos v = createppos := v

let current_function = ref None

let set_current_function f = current_function := Some f

let get_current_function () =
  match !current_function with
  | Some f -> f
  | _ ->
     raise (CCHFailure (LBLOCK [STR "Current function not set"]))


(* --------------------------------------------------- capture sinks ----
   Capture analysis (captures(i, C)): for every pointer
   parameter of the function, a PNoCapture local supporting proof obligation
   is created at every capture sink of the value of the parameter. The sinks
   are classified by CCHCaptureAnalysis; the proof obligations are created
   here, at the positions where the contexts of the other proof obligations
   are constructed, so that they are situated by program contexts. The
   proof obligations created are compared with the (located) sinks found by
   the traversal of CCHCaptureAnalysis (check_capture_proof_obligations). *)

module CA = CCHCaptureAnalysis

let capture_analyses: (varinfo * CA.capture_analysis_int) list ref = ref []

(* (vid of the parameter, kind tag, value, line) of the proof obligations
   created *)
let capture_pos: (int * string * string * int) list ref = ref []

let capture_sink_key (vid: int) (k: CA.capture_sink_kind_t) (e: exp) (line: int) =
  (vid, CA.capture_sink_kind_tag k, p2s (exp_to_pretty e), line)

(* vid of the parameter -> declared captures (channels none or ret) of an
   exported function: guarantees of the module *)
let declared_captures: (int * (capture_channels_t * xpredicate_t)) list ref = ref []

let set_capture_analyses (f: fundec) =
  let params =
    List.filter (fun vinfo ->
        match fenv#get_type_unrolled vinfo.vtype with
        | TPtr _ -> true
        | _ -> false) f.sdecls#get_formals in
  let declared =
    let fname = f.svar.vname in
    if file_contract#is_exported_function fname then
      file_contract#get_declared_captures fname
    else
      [] in
  (* several declarations all hold: the strongest is the guarantee *)
  let declared_for (vinfo: varinfo) =
    List.fold_left (fun acc d ->
        match (acc, d) with
        | (_, XCaptures (ArgValue (ParFormal i, ArgNoOffset), CapNone))
             when i = vinfo.vparam -> Some (CapNone, d)
        | (None, XCaptures (ArgValue (ParFormal i, ArgNoOffset), CapReturn))
             when i = vinfo.vparam -> Some (CapReturn, d)
        | _ -> acc) None declared in
  begin
    capture_pos := [];
    capture_analyses :=
      List.map (fun vinfo ->
          (vinfo, CA.analyze_function_captures f (CA.CSeedParameter vinfo.vid)))
        (List.sort (fun v1 v2 -> Stdlib.compare v1.vparam v2.vparam) params);
    declared_captures :=
      List.filter_map (fun vinfo ->
          match declared_for vinfo with
          | Some d -> Some (vinfo.vid, d)
          | None -> None) params
  end

(* [f an] returns the kind and value of the sink at this position for the
   parameter analyzed by [an], if any. The proof obligation is a supporting
   one (it determines the inferred captures of the parameter), except for a
   parameter of an exported function with declared captures none or ret:
   then it is a primary proof obligation (PPOguarantee) for every sink not
   covered by the declaration (a return sink is covered by ret). *)
let create_capture_pos
      (loc: location)
      (context: program_context_int)
      (f: CA.capture_analysis_int -> (CA.capture_sink_kind_t * exp) option) =
  List.iter (fun (vinfo, an) ->
      match f an with
      | Some (k, e) ->
         let fname = (get_current_function ()).svar.vname in
         let pred = PNoCapture (vinfo, e, k) in
         let guarantee =
           match (List.assoc_opt vinfo.vid !declared_captures, k) with
           | (Some (CapReturn, _), CA.CSReturn) -> None
           | (Some (_, d), _) -> Some d
           | (None, _) -> None in
         begin
           (match guarantee with
            | Some d ->
               if !createppos then
                 (proof_scaffolding#get_ppo_manager fname)#add_guarantee_ppo
                   loc context pred d
            | None ->
               (proof_scaffolding#get_spo_manager fname)#add_local_spo
                 loc context pred);
           capture_pos := (capture_sink_key vinfo.vid k e loc.line) :: !capture_pos
         end
      | None -> ()) !capture_analyses

(* every sink found by the capture analysis must have a proof obligation; a
   sink without one (e.g., in a statement for which no proof obligations are
   created) is reported as an error: the absence of proof obligations is not
   evidence that the parameter is not captured *)
let check_capture_proof_obligations () =
  let fname = (get_current_function ()).svar.vname in
  List.iter (fun (vinfo, an) ->
      let expected =
        List.sort Stdlib.compare
          (List.map (fun (s: CA.capture_sink_t) ->
               capture_sink_key vinfo.vid s.CA.cs_kind s.CA.cs_value
                 s.CA.cs_location.line) an#sinks) in
      let created =
        List.sort Stdlib.compare
          (List.filter (fun (vid, _, _, _) -> vid = vinfo.vid) !capture_pos) in
      if expected = created then
        ()
      else
        let pr (_, k, e, line) = k ^ ":" ^ e ^ "@" ^ (string_of_int line) in
        let missing = List.filter (fun x -> not (List.mem x created)) expected in
        let extra = List.filter (fun x -> not (List.mem x expected)) created in
        log_error_result
          ~tag:"capture proof obligations"
          ~msg:fname
          __FILE__ __LINE__
          ["parameter " ^ vinfo.vname
           ^ ": proof obligations do not match the capture sinks";
           "sinks without proof obligation: "
           ^ (String.concat ", " (List.map pr missing));
           "proof obligations without sink: "
           ^ (String.concat ", " (List.map pr extra))]) !capture_analyses


let current_loc_to_pretty loc =
  let fname = (get_current_function ()).svar.vname in
  LBLOCK [STR " ("; STR fname; STR "@"; INT loc.line; STR ")"]


let add_to_table t name =
  if H.mem t name then
    H.replace t name ((H.find t name) + 1)
  else
    H.add t name 1


let missing_summaries = Hashtbl.create 53

let _add_missing_summary s = add_to_table missing_summaries s

let reset_missing_summaries () = H.clear missing_summaries

let get_missing_summaries () =
  let result = ref [] in
  let _ = H.iter (fun k v -> result := (k,v) :: !result) missing_summaries in
  !result

let add_proof_obligation pred loc (ctxt:program_context_int) =
  if !createppos then
    let fname = (get_current_function ()).svar.vname in
    (proof_scaffolding#get_ppo_manager fname)#add_ppo loc ctxt pred


let create_capture_address_of_po
      (loc: location) (context: program_context_int) (x: exp) (l: lval) =
  create_capture_pos loc context (fun an ->
      match l with
      | (Var (_, vid), _) when an#address_of_is_sink l ->
         Some (CA.CSAddressOfCopy vid, x)
      | _ -> None)


(* the base of CIL's translation of __builtin_offsetof: (size_t) &((T * ) 0)->m *)
let is_cil_offsetof (t: typ) (base: exp) =
  let rec is_zero_const e =
    match e with
    | Const (CInt (i64, _, _)) -> Int64.equal i64 Int64.zero
    | CastE (_, x) -> is_zero_const x
    | _ -> false in
  (match fenv#get_type_unrolled t with TInt _ -> true | _ -> false)
  && (match base with
      | CastE (bt, z) ->
         (match fenv#get_type_unrolled bt with TPtr _ -> true | _ -> false)
         && is_zero_const z
      | _ -> false)


(* postcondition guarantee of an exported function at a return site *)
let add_guarantee_proof_obligation
      pred loc (ctxt: program_context_int) (post: xpredicate_t) =
  if !createppos then
    let fname = (get_current_function ()).svar.vname in
    (proof_scaffolding#get_ppo_manager fname)#add_guarantee_ppo
      loc ctxt pred post


let add_lib_proof_obligation
      pred
      loc
      (ctxt:program_context_int)
      (libfname:string)
      (xpred:xpredicate_t) =
  if !createppos then
    let fname = (get_current_function ()).svar.vname in
    (proof_scaffolding#get_ppo_manager fname)#add_lib_ppo
      loc ctxt pred libfname xpred


let create_po_dereference add env (context: program_context_int) (e: exp) loc =
  let tgttyp =
    TR.tfold
      ~ok:(fun t ->
        match t with
        | TPtr (tt, _) -> tt
        | _ ->
           let f = get_current_function () in
           begin
             log_error_result
               ~tag:"create_po_dereference"
               ~msg:f.svar.vname
               __FILE__ __LINE__
               ["Target type of Mem is not a pointer (assigning void*): "
                ^ (p2s (typ_to_pretty t))
                ^ " (" ^ (p2s (exp_to_pretty e)) ^ "); "
                ^ (p2s (current_loc_to_pretty loc))];
             TVoid []
           end)
      ~error:(fun err ->
        let f = get_current_function () in
        begin
          log_error_result
            ~tag:"create_po_dereference"
            ~msg:f.svar.vname
            __FILE__ __LINE__
            [(String.concat "; " err);
             "Unable to determine type of expression "
             ^ (p2s (exp_to_pretty e))
             ^ " at "
             ^ (p2s (current_loc_to_pretty loc));
             "Assigning void*"];
          TVoid []
        end)
      (type_of_exp env e) in
  begin
    add (PNotNull e) context;
    add (PValidMem e) context;
    add (PInScope e) context;
    (* add (PTypeAtOffset (tgttyp,e)); *)
    add (PLowerBound (tgttyp,e)) context;
    add (PUpperBound (tgttyp,e)) context
  end


let rec create_po_lval
          (env: cfundeclarations_int)
          (context:program_context_int)
          ((host, offset):lval) (loc:location) =
  let add p = add_proof_obligation p loc in
  match host with
  | Var (vname, vid) ->
     TR.tfold
       ~ok:(fun vinfo ->
         create_po_offset env context#add_var offset vinfo.vtype loc)
       ~error:(fun err ->
         log_error_result
           ~tag:"create_po_lval"
           ~msg:env#functionname
           __FILE__ __LINE__
           [(String.concat "; " err);
            "Unable to find variable " ^ vname
            ^ " with vid " ^ (string_of_int vid)])
       (env#get_varinfo_by_vid vid)
  | Mem e ->
     let tgttyp =
       match type_of_exp env e with
       | Ok (TPtr (tt,_)) -> tt
       | Error err ->
          begin
            log_error_result
              ~tag:"create_po_lval"
              ~msg:env#functionname
              __FILE__ __LINE__
              [(String.concat "; " err); "e: " ^ (p2s (exp_to_pretty e))];
            TVoid []
          end
       | Ok ty ->
          begin
            log_error_result
              ~tag:"create_po_lval"
              ~msg:env#functionname
              __FILE__ __LINE__
               ["Expected pointer type, but found " ^ (p2s (typ_to_pretty ty));
               "e: " ^ (p2s (exp_to_pretty e));
               "loc: " ^ (p2s (current_loc_to_pretty loc))];
            TVoid []
          end in
     begin
       create_po_exp ~deref:true env context#add_mem e loc;
       create_po_dereference add env context#add_mem e loc;
       create_po_offset env context#add_mem offset tgttyp loc
     end


and create_po_binop
  ?(deref=false)
  env
  (context:program_context_int)
  binop
  e1
  e2
  t
  loc =
  let add p = add_proof_obligation p loc context in
  let addxop p n = add_proof_obligation p loc (context#add_binop n) in
  let is_ptr_type (e: exp): bool =
    TR.tfold
      ~ok:is_pointer_type
      ~error:(fun err ->
        begin
          log_error_result
            ~tag:"create_po_binop"
            ~msg:env#functionname
            __FILE__ __LINE__
            [(String.concat "; " err); "e: " ^ (p2s (exp_to_pretty e))];
          false
        end)
      (type_of_exp env e) in
  let are_cast_pointer_types e1 e2 =
    match (e1, e2) with
    | (CastE (_, ee1), CastE (_, ee2)) -> (is_ptr_type ee1) && (is_ptr_type ee2)
    | _ -> false in
  match binop with

  | PlusA | MinusA | Mult ->
    begin
      match fenv#get_type_unrolled t with
      | TInt (ik, _) when is_signed_type ik ->
	begin
	  add (PIntUnderflow (binop, e1, e2, ik))  ;
	  add (PIntOverflow (binop, e1, e2, ik))
	end
      | TInt (ik, _) ->
	begin
	  add (PUIntUnderflow (binop, e1, e2, ik))  ;
	  add (PUIntOverflow (binop, e1, e2, ik))
	end
      | TFloat _ -> ()
      | _ ->
         log_error_result
           ~tag:"create_po_binop"
           ~msg:env#functionname
           __FILE__ __LINE__
           ["Unknown arithmetic type in binop expression: "
            ^ (p2s (exp_to_pretty e1))
            ^ (binop_to_print_string binop)
            ^ (p2s (exp_to_pretty e2))
            ^ ": " ^ (p2s (typ_to_pretty t))
            ^ " " ^ (p2s (current_loc_to_pretty loc))]
    end

  | Shiftlt | Shiftrt ->
  (* result is undefined if second operand is negative or if second operand
     is greater than or equal to the width of the promoted left operand,
     ref. C99:6.5.7(3) *)
    begin
      match fenv#get_type_unrolled t with
      | TInt (ik,_) ->
         let ty = get_integer_promotion (TInt (ik, [])) in
	 begin
           match ty with
           | TInt (ikp,_) ->
	      addxop (PNonNegative e2) 2;
	      addxop (PWidthOverflow (e2, ikp)) 2;
              (* C11 6.5.7p4: if E1 has a signed type, E1 << E2 is defined
                 only if E1 is non-negative and E1 * 2^E2 is representable
                 in the result type (the promoted type of E1). *)
              if binop = Shiftlt && is_signed_type ikp then
                begin
                  addxop (PNonNegative e1) 1;
                  add (PIntOverflow (Shiftlt, e1, e2, ikp))
                end
           | _ ->
              raise
                (CCHFailure
                   (LBLOCK [
                        STR "Unexpected type returned by integer promotions: ";
                        typ_to_pretty ty]))
	 end
      | _ ->
         log_error_result
           ~tag:"create_po_binop"
           ~msg:env#functionname
           __FILE__ __LINE__
           ["Unknown shift type in binop expression: "
            ^ (p2s (exp_to_pretty e1))
            ^ (binop_to_print_string binop)
            ^ (p2s (exp_to_pretty e2))
            ^ ": " ^ (p2s (typ_to_pretty t))
            ^ " " ^ (p2s (current_loc_to_pretty loc))]
    end

  (* C99 $6.5.5:
     When integers are divided, the result of the / operator is the algebraic
     quotient with any fractional part discarded.105) If the quotient a/b is
     representable, the expression (a/b)*b + a%b shall equal a;

     C11 $6.5.5 adds the following:
     otherwise, the behavior of both a/b and a%b is undefined.*)
  | Div | Mod ->
     begin
       match fenv#get_type_unrolled t with
       | TInt (ik, _) when is_signed_type ik ->
	  begin
	    add (PIntOverflow (binop, e1, e2, ik));
	    addxop (PNotZero e2) 2
	  end
       | TInt _ ->
          addxop (PNotZero e2) 2
       | TFloat _ ->
          add (PNotZero e2)
       | _ ->
         log_error_result
           ~tag:"create_po_binop"
           ~msg:env#functionname
           __FILE__ __LINE__
           ["Unknown arithmetic type in binop expression: "
            ^ (p2s (exp_to_pretty e1))
            ^ (binop_to_print_string binop)
            ^ (p2s (exp_to_pretty e2))
            ^ ": " ^ (p2s (typ_to_pretty t))
            ^ " " ^ (p2s (current_loc_to_pretty loc))]
     end

  | PlusPI | IndexPI | MinusPI ->
     let tgttyp =
       match fenv#get_type_unrolled t with
       | TPtr (tt,_) -> tt
       | _ ->
	  begin
            log_error_result
              ~tag:"create_po_binop"
              ~msg:env#functionname
              __FILE__ __LINE__
              ["Unknown target type in pointer arithmetic: "
               ^ (p2s (exp_to_pretty e1))
               ^ (binop_to_print_string binop)
               ^ (p2s (exp_to_pretty e2))
               ^ ": " ^ (p2s (typ_to_pretty t))
               ^ " " ^ (p2s (current_loc_to_pretty loc))];
	    TVoid []
 	  end in
     begin
       addxop (PNotNull e1) 1;
       addxop (PValidMem e1) 1;
       addxop (PInScope e1) 1;
       addxop (PLowerBound (tgttyp, e1)) 1;
       addxop (PUpperBound (tgttyp, e1)) 1;
       add (PPtrLowerBound (tgttyp, binop, e1, e2));
       add (if deref then
	      PPtrUpperBoundDeref (tgttyp, binop, e1, e2)
	    else
	      PPtrUpperBound (tgttyp, binop, e1, e2));
     end

  | MinusPP ->
    let tgttyp1_r = get_pointer_expr_target_type env e1 in
    let tgttyp2_r = get_pointer_expr_target_type env e2 in
    let tgttyp1 =
      match tgttyp1_r with
      | Ok t -> t
      | Error err ->
         begin
           log_error_result
             ~tag:"create_po_binop:MinusPP"
             ~msg:env#functionname
             __FILE__ __LINE__
             [(String.concat "; " err); "e1: " ^ (p2s (exp_to_pretty e1))];
           TVoid []
         end in
    let tgttyp2 =
      match tgttyp2_r with
      | Ok t -> t
      | Error err ->
         begin
           log_error_result
             ~tag:"create_po_binop:MinusPP"
             ~msg:env#functionname
             __FILE__ __LINE__
             [(String.concat "; " err); "e2: " ^ (p2s (exp_to_pretty e2))];
           TVoid []
         end in
    let _ =
      if (typ_compare tgttyp1 tgttyp2) = 0 then
        ()
      else
        log_error_result
          ~tag:"create_po_binop:MinusPP"
          ~msg:env#functionname
          __FILE__ __LINE__
          ["Expected equivalent pointer target types in pointer subtraction, "
           ^ "but found: " ^ (p2s (typ_to_pretty tgttyp1)) ^ " and "
           ^ (p2s (typ_to_pretty tgttyp2)) ^ " for operands "
           ^ (p2s (exp_to_pretty e1)) ^ " and "
           ^ (p2s (exp_to_pretty e2)) ^ " at location "
           ^ (p2s (current_loc_to_pretty loc))] in
    begin
      addxop (PNotNull e1) 1;
      addxop (PNotNull e2) 2;
      addxop (PValidMem e1) 1;
      addxop (PValidMem e2) 2;
      addxop (PInScope e1) 1;
      addxop (PInScope e2) 2;
      addxop (PLowerBound (tgttyp1, e1)) 1;
      addxop (PLowerBound (tgttyp2, e2)) 2;
      addxop (PUpperBound (tgttyp1, e1)) 1;
      addxop (PUpperBound (tgttyp2, e2)) 2;
      add (PCommonBase (e1,e2));
      add (PCommonBaseType (e1,e2));
    end

  | Lt | Gt | Le | Ge when is_pointer_type t ->
    begin
      addxop (PNotNull e1) 1;
      addxop (PNotNull e2) 2;
      addxop (PValidMem e1) 1;
      addxop (PValidMem e2) 2;
      addxop (PInScope e1) 1;
      addxop (PInScope e2) 2;
      add (PCommonBase (e1,e2))
    end

  | Lt | Gt | Le | Ge when are_cast_pointer_types e1 e2 ->
     begin
       match (e1, e2) with
       | (CastE (_,ee1), CastE (_, ee2)) ->
          begin
            addxop (PNotNull ee1) 1;
            addxop (PNotNull ee2) 2;
            addxop (PValidMem ee1) 1;
            addxop (PValidMem ee2) 2;
            addxop (PInScope ee1) 1;
            addxop (PInScope ee2) 2;
            add (PCommonBase (ee1,ee2))
          end
       | _ ->
          raise
            (CCHFailure
               (LBLOCK [
                    STR "Internal error in creating primary proof obligations"]))
     end
  | _ -> ()


and create_po_exp
  ?(deref=false)
  ?(ptrcmp=false)
  (env: cfundeclarations_int)
  (context: program_context_int)
  (x: exp)
  (loc: location) =
  let has_struct_type (vname: string) (vid: int) =
    TR.tfold
      ~ok:(fun vinfo ->
        match fenv#get_type_unrolled vinfo.vtype with
        | TComp _ -> true
        | _ -> false)
      ~error:(fun err ->
        begin
          log_error_result
            ~tag:"create_po_exp"
            ~msg:"create_po_exp"
            __FILE__ __LINE__
            [(String.concat "; " err);
             "Unable to retrieve varinfo for variable " ^ vname;
             "x: " ^ (p2s (exp_to_pretty x))];
          false
        end)
      (env#get_varinfo_by_vid vid) in

  let add p = add_proof_obligation p loc context in
  let add_int_cast (ikfrom:ikind) (ikto:ikind) (e:exp) =
    if ikfrom = ikto then
      ()
    else if is_signed_type ikfrom && is_signed_type ikto then
      begin
        add (PSignedToSignedCastLB (ikfrom, ikto, e));
        add (PSignedToSignedCastUB (ikfrom, ikto, e))
      end
    else if is_signed_type ikfrom && is_unsigned_type ikto then
      begin
        add (PSignedToUnsignedCastLB (ikfrom, ikto, e));
        add (PSignedToUnsignedCastUB (ikfrom, ikto, e))
      end
    else if is_unsigned_type ikfrom && is_signed_type ikto then
      add (PUnsignedToSignedCast (ikfrom, ikto, e))
    else
      add (PUnsignedToUnsignedCast (ikfrom, ikto, e)) in
   match x with
   | Const _ -> ()

   | Lval (Var (vname, vid), NoOffset) when has_struct_type vname vid ->
      let vinfo = TR.tget_ok (env#get_varinfo_by_vid vid) in
      begin
        match fenv#get_type_unrolled vinfo.vtype with
        | TComp (tckey, _) ->
           let cinfo = fenv#get_comp tckey in
           begin
             List.iter (fun f ->
                 add
                   (PInitialized
                      (Var (vname,vid), Field ((f.fname, f.fckey), NoOffset))))
               cinfo.cfields;
             create_po_lval env context#add_lval (Var (vname, vid), NoOffset) loc
           end
        | _ -> ()
      end

  | Lval lval ->
    begin
      add (PInitialized lval);
      create_po_lval env context#add_lval lval loc
    end

  | SizeOf _ -> ()

  (* expression is not evaluated; only its type is determined *)
  | SizeOfE _ -> ()

  | SizeOfStr _ -> ()

  | AlignOf _ -> ()

  | AlignOfE _ -> ()

  | UnOp (_unop, e, _t) -> create_po_exp env context#add_unop e loc

  | BinOp (binop, e1, e2, t) ->
    (* CIL's form of a pointer comparison: the conversions of the operands
       to an integer type are not capture sinks (CCHCaptureAnalysis) *)
    let ptrcmp =
      List.exists (fun (_, an) -> an#is_pointer_comparison binop e1 e2)
        !capture_analyses in
    begin
      create_po_exp ~deref ~ptrcmp env (context#add_binop 1) e1 loc;
      create_po_exp ~deref ~ptrcmp env (context#add_binop 2) e2 loc;
      create_po_binop ~deref env context binop e1 e2 t loc
    end

  | Question (e1, e2, e3, _t) ->
    begin
      create_po_exp env (context#add_question 1) e1 loc;
      create_po_exp ~deref env (context#add_question 2) e2 loc;
      create_po_exp ~deref env (context#add_question 3) e3 loc
    end

  (* CIL translates __builtin_offsetof (T, m), the expansion of offsetof in
     gcc's stddef.h, into (size_t) &((T * ) 0)->m. The source has no null
     pointer dereference: offsetof is an integer constant expression
     (C11 7.19p3), so no proof obligations are generated for the translated
     form (they used to be discharged as absolute addresses). *)
  | CastE (t, AddrOf (Mem base, _)) when is_cil_offsetof t base -> ()

  | CastE (t, e) ->
    let exptyp_r = TR.tmap fenv#get_type_unrolled (type_of_exp env e) in
    let tgttyp = fenv#get_type_unrolled t in
    let _ =
      match (exptyp_r, tgttyp)  with
      | (Ok (TInt (ik1, _)), TInt (ik2,_ )) -> add_int_cast ik1 ik2 e
      (* conversions from or to an enumerated type are conversions from or to
         its compatible integer type (C11 6.7.2.2p4; a conversion to an
         enumerated type also gets the enumeration-membership check *)
      | (Ok (TEnum _ as t1), (TInt _ | TEnum _))
        | (Ok (TInt _ as t1), TEnum _) ->
         begin
           (match (integer_kind_of_type t1, integer_kind_of_type tgttyp) with
            | (Some ik1, Some ik2) -> add_int_cast ik1 ik2 e
            | _ -> ());
           (match tgttyp with
            | TEnum _ -> add (PCast (t1, tgttyp, e))
            | _ -> ())
         end
      | (Ok (TPtr (tt1, _)), TPtr (tt2, _)) ->
         add (PPointerCast (tt1,tt2,e))  (* may need additional int cast *)
      | (Ok exptyp, _) -> add (PCast (exptyp, tgttyp, e))
      | (Error err, _) ->
         log_error_result
           ~tag:"create_po_exp:CastE"
           ~msg:env#functionname
           __FILE__ __LINE__
           [(String.concat "; " err);
            "Unable to determine type of expression: "
            ^ (p2s (exp_to_pretty e))] in
    begin
      create_capture_pos loc context (fun an ->
          if (not ptrcmp) && an#conversion_is_sink t e then
            Some (CA.CSIntegerConversion t, e)
          else
            None);
      create_po_exp ~deref env context#add_cast e loc
    end

  | AddrOf l ->
     begin
       create_capture_address_of_po loc context x l;
       create_po_lval env context#add_addrof l loc
     end

  | AddrOfLabel _ -> ()

  | StartOf l ->
     begin
       create_capture_address_of_po loc context x l;
       create_po_lval env context#add_startof l loc
     end

  | FnApp _ | CnApp _ -> ()


and create_po_offset
   env
   (context:program_context_int)
   (o:offset)
   (hosttyp:typ)
   (loc:location) =
  let add p = add_proof_obligation p loc context in
  match o with
  | NoOffset -> ()

  | Field ((fname, ckey), oo) ->
     begin
       match fenv#get_type_unrolled hosttyp with
       | TComp (tckey, _) ->
	  if tckey = ckey then
	    let ftype = fenv#get_field_type ckey fname in
	    create_po_offset env (context#add_field_offset fname) oo ftype loc
	  else
            log_error_result
              ~tag:"create_po_offset:Field"
              ~msg:env#functionname
              __FILE__ __LINE__
              ["field offset: mismatch in host type key and field key";
               "Field key: " ^ (string_of_int ckey);
               "host key: " ^ (string_of_int tckey);
	       (p2s (current_loc_to_pretty loc))]
       | _ ->
          log_error_result
            ~tag:"create_po_offset:Field"
            ~msg:env#functionname
            __FILE__ __LINE__
            ["field offset: host type is not a struct";
             "Field: " ^ fname;
             "host type: " ^ (p2s (typ_to_pretty hosttyp));
             (p2s (current_loc_to_pretty loc))]
     end

  | Index (exp, oo) ->
     begin
       match fenv#get_type_unrolled hosttyp with
       | TArray (tt, Some len, _) ->
	  begin
	    add (PIndexLowerBound exp);
	    add (PIndexUpperBound (exp,len));
	    create_po_exp env context#add_index exp loc;
	    create_po_offset env context#add_index_offset oo tt loc
	  end
       | TArray (_, _, _) ->
          log_error_result
            ~tag:"create_po_offset:Index"
            ~msg:env#functionname
            __FILE__ __LINE__
            ["array without length";
             (p2s (offset_to_pretty o)) ^ " on "
             ^ (p2s (typ_to_pretty hosttyp))
	     ^ (p2s (current_loc_to_pretty loc))]
       | _ ->
          log_error_result
            ~tag:"create_po_offset:Index"
            ~msg:env#functionname
            __FILE__ __LINE__
            ["index of non-array type";
             (p2s (offset_to_pretty o)) ^ " on "
             ^ (p2s (typ_to_pretty hosttyp))
	     ^ (p2s (current_loc_to_pretty loc))]
     end


and _create_po_dereference_range
  add
  (env: cfundeclarations_int)
  (context:program_context_int)
  (base:exp)
  (len:exp)
  (loc:location) =
  let add p = add p context in
  let tgttyp =
    match type_of_exp env base with
    | Ok (TPtr (tt, _)) -> tt
    | Ok ty ->
       begin
         log_error_result
           ~tag:"create_po_dereference_range"
           ~msg:env#functionname
           __FILE__ __LINE__
           ["Expected pointer type for expression e in Mem e, but found "
            ^ (p2s (typ_to_pretty ty)) ^ " at "
            ^ (p2s (current_loc_to_pretty loc))];
         TVoid []
       end
    | Error err ->
       begin
         log_error_result
           ~tag:"create_po_dereference_range"
           ~msg:env#functionname
           __FILE__ __LINE__
           [(String.concat "; " err);
            "Unable to determine type of base: " ^ (p2s (exp_to_pretty base))];
         TVoid []
       end in
  begin
    add (PNotNull base);
    add (PValidMem base);
    add (PInScope base);
    (* add (PTypeAtOffset (tgttyp, base)); *)
    add (PLowerBound (tgttyp, base));
    add (PPtrUpperBoundDeref (tgttyp, PlusPI, base, len))
  end


and _create_po_dereference_range_read add env
  (context:program_context_int)
  (base:exp) (len:exp) (loc:location) =
  begin
    _create_po_dereference_range add env context#add_deref_read base len loc;
    add (PInitializedRange (base, len)) context
  end


(* get_arg retrieves the argument that corresponds to the term given in the
   function summary spec. In the process of retrieving the argument it may
   generate proof obligations for sub-expressions; these predicates are returned
   with the argument.
   Returns:
      (list of predicates, argument expr, argument indices)
 *)
and get_arg
(env: cfundeclarations_int)
(s:s_term_t)
(args:exp list): (po_predicate_t list * exp * int list) =
  match s with
  | ArgValue (ParFormal i, ArgNoOffset) ->
     if List.length args >= i then
       ([], List.nth args (i-1), [i])
     else
       raise
         (CCHFailure
            (LBLOCK [
                 STR "Expected at least ";
                 INT i;
                 STR " arguments, but found ";
                 INT (List.length args)]))

  | NumConstant i ->
     ([], make_constant_exp i, [])

  | NamedConstant s -> ([], CnApp (s,[], TInt (IInt,[])), [])

  | ArgAddressedValue (ptr, ArgNoOffset) ->
    let (p, a, i) = get_arg env ptr args in
    let expp =
      TR.tfold
        ~ok:(fun t -> [PLowerBound (t, a); PUpperBound (t, a)])
        ~error:(fun err ->
          begin
            log_error_result
              ~tag:"get_arg:ArgAddressedValue"
              ~msg:env#functionname
              __FILE__ __LINE__
              [(String.concat "; " err);
               "Unable to determine type of argument " ^ (p2s (exp_to_pretty a))];
            []
          end)
        (type_of_exp env a) in
    (p @ expp, Lval (Mem a,NoOffset),i)

  | ArgNullTerminatorPos arg ->
    let (p, a, i) = get_arg env arg args in
    (p, CnApp ("ntp", [Some a], TInt (IInt, [])), i)

  | ArithmeticExpr (op, arg1, arg2) ->
     let get_kind (e: exp) =
       match type_of_exp env e with
       | Ok (TInt (ik, _)) -> ik
       | Ok ty ->
          begin
            log_error_result
              ~tag:"get_arg:ArithmeticExpr"
              ~msg:env#functionname
              __FILE__ __LINE__
              ["Expected to find Int, but found " ^ (p2s (typ_to_pretty ty))
               ^ " for expression " ^ (p2s (exp_to_pretty e))];
            IInt
          end
       | Error err ->
          begin
            log_error_result
              ~tag:"get_arg:ArithmeticExpr"
              ~msg:env#functionname
              __FILE__ __LINE__
              [(String.concat "; " err);
               "Unable to determine type of expression "
               ^ (p2s (exp_to_pretty e))];
            IInt
          end in
    let (p1, a1, i) = get_arg env arg1 args in
    let (p2, a2, j) = get_arg env arg2 args in
    let expp =
      TR.tfold
        ~ok:(fun t ->
          if is_pointer_type t then
            TR.tfold
              ~ok:(fun destty ->
	        [PPtrLowerBound (destty, op, a1, a2);
	         PPtrUpperBoundDeref (destty, op, a1, a2)])
              ~error:(fun err ->
                begin
                  log_error_result
                    ~tag:"get_arg:ArithmeticExpr"
                    ~msg:env#functionname
                    __FILE__ __LINE__
                    [(String.concat "; " err);
                     "Unable to determine pointer target expression of argument "
                     ^ (p2s (exp_to_pretty a1))];
                  []
                end)
              (get_pointer_expr_target_type env a1)
          else
	    let k = get_kind a1 in
            if is_signed_type k then
	      [PIntUnderflow (op, a1, a2, k); PIntOverflow (op, a1, a2, k)]
            else
	      [PUIntUnderflow (op, a1, a2, k); PUIntOverflow (op, a1, a2, k)])
        ~error:(fun err ->
          begin
            log_error_result
              ~tag:"get_arg:ArithmeticExpr"
              ~msg:env#functionname
              __FILE__ __LINE__
              [(String.concat "; " err);
               "Unable to determine signedness of the type of argument: "
               ^ (p2s (exp_to_pretty a1))];
            []
          end)
        (type_of_exp env a1) in
    TR.tfold
      ~ok:(fun t -> (p1 @ p2 @ expp, BinOp (op, a1, a2, t), i @ j))
      ~error:(fun err ->
        begin
          log_error_result
            ~tag:"get_arg:ArithmeticExpr"
            ~msg:env#functionname
            __FILE__ __LINE__
            [(String.concat "; " err);
             "Unable to determine the type of argument a1: "
             ^ (p2s (exp_to_pretty a1));
             "Using signed integer"];
          (p1 @ p2 @ expp, BinOp (op, a1, a2, TInt (IInt, [])), i @ j)
        end)
      (type_of_exp env a1)

  | RuntimeValue ->
     ([], CnApp ("runtime-value", [], TInt (IInt, [])), [])

  | MinValue (t1, t2) ->
     let (p1, a1, i) = get_length_arg env t1 args in
     let (p2, a2, j) = get_length_arg env t2 args in
     (p1 @ p2, CnApp ("min", [Some a1; Some a2], TInt (IInt, [])), i @ j)

  | _ ->
     raise
       (CCHFailure
          (LBLOCK [
               STR "Argument ";
	       s_term_to_pretty s;
               STR " not recognized"]))


(* Length terms denote mathematical quantities (e.g., ntp(s) + 1 in a min
   length), not C expressions evaluated by the callee; no overflow or pointer
   arithmetic obligations are generated for their arithmetic. *)
and get_length_arg
      (env: cfundeclarations_int)
      (s: s_term_t)
      (args: exp list): (po_predicate_t list * exp * int list) =
  match s with
  | ArithmeticExpr (op, t1, t2) ->
     let (p1, a1, i) = get_length_arg env t1 args in
     let (p2, a2, j) = get_length_arg env t2 args in
     (p1 @ p2, BinOp (op, a1, a2, TInt (IInt, [])), i @ j)
  | _ -> get_arg env s args


and get_input_format_proofobligations env argspec arg =
  let argtype = type_of_exp env arg in
  let get_po (argtype: typ traceresult) (tgttype: typ) =
    match argtype with
    | Ok (TPtr (ty,_)) ->  [PPointerCast (ty, tgttype, arg)]
    | Ok ty -> [PFormatCast (ty, TPtr (tgttype, []) ,arg)]
    | Error err ->
       begin
         log_error_result
           ~tag:"get_input_format_proofobligations"
           ~msg:env#functionname
           __FILE__ __LINE__
           [(String.concat "; " err);
            "Unable to determine type of argument: " ^ (p2s (exp_to_pretty arg))];
         []
       end in
  if argspec#is_scanset then (* TBD: add user bound *)
    (get_po argtype (TInt (IChar, []))) @ [PNotNull arg]
  else
    let conversion = argspec#get_conversion in
    match conversion with
    | IntConverter | DecimalConverter ->
       if argspec#has_lengthmodifier then
         match argspec#get_lengthmodifier with
         | CharModifier ->
            (get_po argtype (TInt (ISChar, []))) @ [PNotNull arg]
         | ShortModifier ->
            (get_po argtype (TInt (IShort, []))) @ [PNotNull arg]
         | LongModifier ->
            (get_po argtype (TInt (ILong, []))) @ [PNotNull arg]
         | LongLongModifier ->
            (get_po argtype (TInt (ILongLong, []))) @ [PNotNull arg]
         | IntMaxModifier | SizeModifier | PtrDiffModifier ->
            (* check; may not be correct *)
            (get_po argtype (TInt (ILong, []))) @ [PNotNull arg]
         | _ ->
            begin
              ch_error_log#add
                "format arguments"
                (LBLOCK [STR "Length modifier does not apply"]);
              []
            end
       else
         (get_po argtype (TInt (IInt, []))) @ [PNotNull arg]

    | UnsignedOctalConverter
      | UnsignedDecimalConverter
      | UnsignedHexConverter _ ->
       (get_po argtype (TInt (IUInt, []))) @ [PNotNull arg]

    | FixedDoubleConverter _
      | ExpDoubleConverter _
      | FlexDoubleConverter _
      | HexDoubleConverter _ ->
       (get_po argtype (TFloat (FFloat, []))) @ [PNotNull arg]

    | UnsignedCharConverter ->
       if argspec#has_lengthmodifier then
         match argspec#get_lengthmodifier with
         | LongModifier | LongLongModifier ->
            begin
              match argspec#get_fieldwidth with
              | FieldwidthConstant i ->
                 let len = Const (CInt (Int64.of_int i, IInt, None)) in
                 (get_po argtype (TInt (IUShort, [])))
                 @ [PNotNull arg;
                    PPtrUpperBound (TInt (IUShort, []), PlusPI, arg, len)]
              | _ ->  (* TBD: add user bound *)
                 (get_po argtype (TInt (IUShort, []))) @ [PNotNull arg]
            end
         | _ ->
            if argspec#has_fieldwidth then
              match argspec#get_fieldwidth with
              | FieldwidthConstant i ->
                 let len = Const (CInt (Int64.of_int i, IInt, None)) in
                 (get_po argtype (TInt (IChar, [])))
                 @ [PNotNull arg;
                    PPtrUpperBound (TInt (IChar, []), PlusPI, arg, len)]
              | _ -> (* TBD: add user bound *)
                 (get_po argtype (TInt (IChar, []))) @ [PNotNull arg]
            else
              []    (* TBD: check *)
       else
         if  argspec#has_fieldwidth then
           match argspec#get_fieldwidth with
           | FieldwidthConstant i ->
              let len = Const (CInt (Int64.of_int i, IInt, None)) in
              (get_po argtype (TInt (IChar,[])))
              @ [PNotNull arg;
                 PPtrUpperBound (TInt (IChar,[]), PlusPI, arg, len)]
           | _ -> (* TBD: add user bound *)
              (get_po argtype (TInt (IChar,[]))) @ [PNotNull arg]
         else
           []   (*  TBD: check *)

    | StringConverter ->
       begin (* TBD: add user bound *)
         if argspec#has_lengthmodifier then
           match argspec#get_lengthmodifier with
           | LongModifier | LongLongModifier ->
              (get_po argtype (TInt (IUShort,[]))) @ [PNotNull arg]
           | _ ->
              (get_po argtype (TInt (IChar,[]))) @ [PNotNull arg]
         else
           (get_po argtype (TInt (IChar,[]))) @ [PNotNull arg]
       end

    | PointerConverter ->  (* TBD: add user bound *)
       (get_po argtype (TPtr (TVoid [], []))) @ [PNotNull arg]

    | OutputArgument ->
       (get_po argtype (TInt (IInt, []))) @ [PNotNull arg]


and get_output_format_proofobligations env argspec arg =
  let conversion = argspec#get_conversion in
  let argtype = type_of_exp env arg in
  let get_int_cast (ikfrom: ikind) (ikto: ikind) (e: exp) =
    if ikfrom = ikto then
      []
    else if is_signed_type ikfrom && is_signed_type ikto then
      [PSignedToSignedCastLB (ikfrom, ikto, e);
        PSignedToSignedCastUB (ikfrom, ikto, e)]
    else if is_signed_type ikfrom && is_unsigned_type ikto then
       [PSignedToUnsignedCastLB (ikfrom, ikto, e);
         PSignedToUnsignedCastUB (ikfrom, ikto, e)]
    else if is_unsigned_type ikfrom && is_signed_type ikto then
      [PUnsignedToSignedCast (ikfrom, ikto, e)]
    else
      [PUnsignedToUnsignedCast (ikfrom, ikto, e)] in
  let get_po ty2 =
    match (argtype, ty2) with
    | (Ok (TInt (ik1, _)), TInt (ik2, _)) -> get_int_cast ik1 ik2 arg
    | (Ok (TEnum _ as t1), TInt (ik2, _)) ->
       (match integer_kind_of_type t1 with
        | Some ik1 -> get_int_cast ik1 ik2 arg
        | None -> [PFormatCast (t1, ty2, arg)])
    | (Ok ty, _) -> [PFormatCast (ty, ty2, arg)]
    | (Error err, _) ->
       begin
         log_error_result
           ~tag:"get_output_format_proofobligations"
           ~msg:env#functionname
           __FILE__ __LINE__
           [(String.concat "; " err);
            "Unable to determine type of argument " ^ (p2s (exp_to_pretty arg))];
         []
       end in
  match conversion with

  | IntConverter | DecimalConverter ->
     if argspec#has_lengthmodifier then
       match argspec#get_lengthmodifier with
       | CharModifier -> get_po (TInt (ISChar, []))
       | ShortModifier -> get_po (TInt (IShort, []))
       | LongModifier -> get_po (TInt (ILong, []))
       | LongLongModifier -> get_po (TInt (ILongLong, []))
       | IntMaxModifier | SizeModifier | PtrDiffModifier ->
          get_po (TInt (ILong, []))     (* check; may not be correct *)
       | _ ->
          begin
            log_error_result
              ~tag:"get_output_format_proofobligations"
              ~msg:env#functionname
              __FILE__ __LINE__
              ["Length modifier does not apply"];
            []
          end
     else
       TR.tfold
         ~ok:(fun ty -> [PFormatCast (ty, TInt (IInt, []), arg)])
         ~error:(fun err ->
           begin
             log_error_result
               ~tag:"get_output_format_proofobligations"
               ~msg:env#functionname
               __FILE__ __LINE__
               [(String.concat "; " err);
                "Unable to determine type of argument " ^ (p2s (exp_to_pretty arg))];
             []
           end)
         argtype

  | UnsignedOctalConverter
    | UnsignedDecimalConverter
    | UnsignedHexConverter  _ ->
     if argspec#has_lengthmodifier then
       match argspec#get_lengthmodifier with
       | CharModifier -> get_po (TInt (IUChar,[]))
       | ShortModifier -> get_po (TInt (IUShort, []))
       | LongModifier -> get_po (TInt (IULong, []))
       | LongLongModifier -> get_po (TInt (IULongLong, []))
       | IntMaxModifier | SizeModifier | PtrDiffModifier ->
          get_po (TInt (IULong, []))    (* check; may not be correct *)
       | _ ->
          begin
            log_error_result
              ~tag:"get_output_format_proofobligations"
              ~msg:env#functionname
              __FILE__ __LINE__
              ["Length modifier does not apply"];
            []
          end
     else
       TR.tfold
         ~ok:(fun ty -> [PFormatCast (ty, TInt (IUInt, []), arg)])
         ~error:(fun err ->
           begin
             log_error_result
               ~tag:"get_output_format_proofobligations"
               ~msg:env#functionname
               __FILE__ __LINE__
               [(String.concat "; " err);
                "Unable to determine type of argument "
                ^ (p2s (exp_to_pretty arg))];
             []
           end)
         argtype

  | FixedDoubleConverter _
    | ExpDoubleConverter _
    | FlexDoubleConverter _
    | HexDoubleConverter _ ->
     if argspec#has_lengthmodifier then
       match argspec#get_lengthmodifier with
       | LongDoubleModifier -> get_po (TFloat (FLongDouble, []))
       | _ ->
          begin
            log_error_result
              ~tag:"get_output_format_proofobligations"
              ~msg:env#functionname
              __FILE__ __LINE__
              ["Length modifier does not apply"];
            []
          end
     else
       TR.tfold
         ~ok:(fun ty -> [PFormatCast(ty, TFloat (FDouble, []), arg)])
         ~error:(fun err ->
           begin
             log_error_result
               ~tag:"get_output_format_proofobligations"
               ~msg:env#functionname
               __FILE__ __LINE__
               [(String.concat "; " err);
                "Unable to determine type of argument "
                ^ (p2s (exp_to_pretty arg))];
             []
           end)
         argtype

  | UnsignedCharConverter -> get_po (TInt (IUChar, []))

  | StringConverter ->
     TR.tfold
       ~ok:(fun ty ->
         if is_pointer_type ty then
           let argptrtotype =
             TR.tget_ok (get_pointer_expr_target_type env arg) in
           let lenarg = CnApp ("ntp", [Some arg], TInt (IInt, [])) in
           (* TBD: may have precision *)
           let dsttype = TInt (IChar, []) in
           let ptrcast = PPointerCast(argptrtotype, dsttype, arg) in
           let notnull = PNotNull arg in
           let nullterminated = PNullTerminated arg in
           let ptrupperbound = PPtrUpperBound(dsttype, PlusPI, arg, lenarg) in
           let initializedrange = PInitializedRange (arg, lenarg) in
           [ptrcast; notnull; nullterminated; ptrupperbound; initializedrange]
         else
           let dsttype = TPtr (TInt (IChar, []), []) in
           let cast = PFormatCast(ty, dsttype, arg) in
           begin
             log_error_result
               ~tag:"get_output_format_proofobligations"
               ~msg:env#functionname
               __FILE__ __LINE__
               ["String argument is not a pointer type: "
                ^ (p2s (typ_to_pretty ty))];
             [cast]
           end)
       ~error:(fun err ->
         begin
           log_error_result
             ~tag:"get_output_format_proofobligations"
             ~msg:env#functionname
             __FILE__ __LINE__
             [(String.concat "; " err);
              "Unable to determine type of argument "
              ^ (p2s (exp_to_pretty arg))];
           []
         end)
       argtype

  | PointerConverter ->
     TR.tfold
       ~ok:(fun ty ->
         if is_pointer_type ty then
           let argptrtotype =
             TR.tget_ok (get_pointer_expr_target_type env arg) in
           [PPointerCast (argptrtotype, TVoid [], arg)]
         else
           begin
             log_error_result
               ~tag:"get_output_format_proofobligations"
               ~msg:env#functionname
               __FILE__ __LINE__
               ["Pointer converter argument is not a pointer type: "
                ^ (p2s (typ_to_pretty ty))];
             []
           end)
       ~error:(fun err ->
         begin
           log_error_result
             ~tag:"get_output_format_proofobligations"
             ~msg:env#functionname
             __FILE__ __LINE__
             [(String.concat "; " err);
              "Unable to determine type of argument: "
              ^ (p2s (exp_to_pretty arg))];
           []
         end)
       argtype

  | OutputArgument ->
     TR.tfold
       ~ok:(fun ty ->
         if is_pointer_type ty then
           let argptrtotype =
             TR.tget_ok (get_pointer_expr_target_type env arg) in
           let ptrcast = PPointerCast (argptrtotype, TInt (IInt, []), arg) in
           let notnull = PNotNull arg in
           [ptrcast; notnull]
         else
           begin
             log_error_result
               ~tag:"get_output_format_proofobligations"
               ~msg:env#functionname
               __FILE__ __LINE__
               ["Output argument is not a pointer type: "
                ^ (p2s (typ_to_pretty ty))];
             []
           end)
       ~error:(fun err ->
         begin
           log_error_result
             ~tag:"get_outout_format_proofobligations"
             ~msg:env#functionname
             __FILE__ __LINE__
             [(String.concat "; " err);
              "Unable to determine type of argument: "
              ^ (p2s (exp_to_pretty arg))];
           []
         end)
       argtype


and get_format_spec
(env: cfundeclarations_int) (args:exp list) (index:int) (isinput:bool) =
  if List.length args >= index then
    let fmtstring = List.nth args (index - 1) in
    match fmtstring with
    | Const (CStr s)
      | CastE (_,Const (CStr s)) ->
       let (str, ishex, len) = mk_constantstring s in
       if ishex then
         begin
           log_error_result
             ~tag:"get_format_spec"
             ~msg:env#functionname
             __FILE__ __LINE__
             ["Encountered format string with control characters";
              "length: " ^ (string_of_int len)];
           None
         end
       else
         begin
           try
             Some (parse_formatstring str isinput)
           with
             CHFailure p ->
             begin
               log_error_result
                 ~tag:"get_format_spec"
                 ~msg:env#functionname
                 __FILE__ __LINE__
                 ["Unable to parse format string: " ^ str; "Error: " ^ (p2s p)];
               None
             end
         end
    | _ ->
       begin
         log_error_result
           ~tag:"get_format_spec"
           ~msg:env#functionname
           __FILE__ __LINE__
           ["Format string is not a constant string: "
            ^ (p2s (exp_to_pretty fmtstring))];
         None
       end
  else
    begin
      log_error_result
        ~tag:"get_format_spec"
        ~msg:env#functionname
        __FILE__ __LINE__
        ["Format argument not found in arguments"];
      None
    end


and get_formatargs_po
(env: cfundeclarations_int) (args: exp list) (index: int) (isinput: bool) =
  match get_format_spec env args index isinput with
  | Some fmtspec ->
     let argspecs = fmtspec#get_arguments in
     begin
       match get_slice args index (List.length argspecs) with
       | Some fmtargs ->
          let pv = (List.length argspecs, fmtargs) in
          let argspecs = List.mapi (fun i a -> (i+index,a)) argspecs in
          let args_pos =
            List.map2 (fun (i, argspec) arg ->
                let pfmt =
                  if isinput then
                    get_input_format_proofobligations env argspec arg
                  else
                    get_output_format_proofobligations env argspec arg in
                (i, pfmt)) argspecs fmtargs in
          (pv, args_pos)
       | _ ->
          let fmtargs = list_suffix index args in
          begin
            log_error_result
              ~tag:"get_formatargs_po"
              ~msg:env#functionname
              __FILE__ __LINE__
              ["Expected " ^ (string_of_int (List.length argspecs))
               ^ " arguments, but found only "
               ^ (string_of_int ((List.length args) - index))
               ^ " arguments for format string: "
               ^ (p2s fmtspec#toPretty)
               ^ " at index " ^ (string_of_int index)];
            ((List.length argspecs,fmtargs), [])
          end
     end
  | _ ->
     ((-1, []), [])


(* ---------------------------------------------------------------------
 * The preconditions PreDerefRead and PreDerefWrite denote minimum
 * required buffer sizes. These are converted into proof obligations
 * of type PLowerBound and PPtrUpperBound. Although the intention
 * is to dereference the buffer, we can use PPtrUpperBound instead of
 * PPtrUpperBoundDeref, because indicating a buffer size of n indicates
 * to the receiver that it can access the buffer up to element n-1 and
 * iterate to element n, which is represented by PPtrUpperBound.
 * --------------------------------------------------------------------- *)
and get_precondition_po_predicates
(env: cfundeclarations_int)
(pre: xpredicate_t)
args
(context:program_context_int)
(loc: location) =
  let get_tgttyp (e: exp): typ =
    TR.tfold
      ~ok:(fun ty -> ty)
      ~error:(fun err ->
        let _ =
          log_error_result
            ~tag:"get_precondition_po_predicates"
            ~msg:env#functionname
            __FILE__ __LINE__
            [(String.concat "; " err);
             "Unable to determine target type of expression "
             ^ (p2s (exp_to_pretty e));
             (p2s (current_loc_to_pretty loc))] in
        TVoid [])
      (get_pointer_expr_target_type env e) in

  let geta t = get_arg env t args in
  let addx argslist predicatelist =
    let x = match argslist with
      | [] -> context
      | [i] -> context#add_arg i
      | l -> context#add_args l in
    List.map (fun p -> (x,p)) predicatelist in
  let rec get_suffix l i =
    if i <= 0 then l else get_suffix (List.tl l) (i-1) in
  try
    match pre with

    (* XConditional (guard, p): no proof obligation if the guard is false for
       the arguments of the call (syntactically, e.g., a null pointer
       constant for a not-null guard, or a constant argument for a
       comparison with a constant); otherwise, true or unknown, the proof
       obligations of p (stronger than required if unknown). *)
    | XConditional (guard, p) ->
       begin
         match CCHExternalPredicate.eval_xguard
                 ~intvalue:CCHTypesUtil.constant_arg_value guard args with
         | Some false -> []
         | _ -> get_precondition_po_predicates env p args context loc
       end

    | XNotNull s -> let (p, a, i) = geta s in addx i (p @ [PNotNull a])

    | XNull s -> let (p, a, i) = geta s in addx i (p @ [PNull a])

    | XNullTerminated s ->
       let (p, a, i) = geta s in addx i (p @ [PNullTerminated a])

    | XControlledResource (r,s) ->
       let (p, a, i) = geta s in addx i (p  @ [PControlledResource (r, a)])

    (* A one-element buffer (IndexSize 1) is not special: a pointer of type
       T * need not point to an object of type T (past-the-end pointer,
       cast from a smaller buffer), so it gets ptr-upper-bound(dest, 1, T)
       as any other index-size length (case below). *)

    | XBuffer (dest, FormattedOutputSize arg) ->
       let (p1, destArg, i1) = geta dest in
       let (p2, _fmtArg, i2) = geta arg in
       let destType = get_tgttyp destArg in
       let fmtargs =
         match i2 with
         | [index] -> List.map (fun a -> Some a) (get_suffix args (index-1))
         | _ -> [] in
       let lenArg =
         CnApp ("formatted-output-size", fmtargs , TInt (IInt, [])) in
       (addx i1 p1)
       @ (addx i2 p2)
       @ (addx i1 [PPtrUpperBound (destType, PlusPI, destArg, lenArg)])

    | XBuffer (dest, IndexSize (ArgNullTerminatorPos arg)) ->
      let (p1, destArg, i1) = geta dest in
      let (p2, strArg, i2) = geta arg in
      let destType = get_tgttyp destArg in
      let lenArg = CnApp ("ntp", [Some strArg], TInt (IInt, [])) in
      (addx i1 p1)
      @ (addx i2 p2)
      @ (addx i1[PPtrUpperBound (destType, PlusPI, destArg, lenArg)])

    | XBuffer (dest, IndexSize len) ->
      let (p1, destArg, i1) = geta dest in
      let (p2, len, i2) = geta len in
      let destType = get_tgttyp destArg in
      (* a function is not an object (C11 6.2.5p1): no bound for a pointer
         to a function (e.g., deref-read of a qsort comparator) *)
      let isfun =
        match fenv#get_type_unrolled destType with TFun _ -> true | _ -> false in
      (addx i1 p1)
      @ (addx i2 p2)
      @ (if isfun then []
         else addx i1 [PPtrUpperBound (destType, PlusPI,destArg, len)])

    (* A byte-size length is a number of bytes, independent of the declared
       type of the argument (e.g., recvfrom: address_len bytes of a
       struct sockaddr_in6 passed as struct sockaddr * ). PPtrUpperBound counts
       its length in units of its type (C11 6.5.6p8), so the type is char.
       Converting to elements of the target type instead (len / sizeof(T))
       would be wrong for lengths that are not a multiple of sizeof(T). *)
    | XBuffer (dest, ByteSize len) ->
       let (p1, destArg, i1) = geta dest in
       let (p2, len, i2) = geta len in
       (addx i1 p1)
       @ (addx i2 p2)
       @ (addx i1 [PPtrUpperBound (TInt (IChar, []), PlusPI, destArg, len)])

    | XBuffer (dest, len) ->
       let (p1,destArg,i1) = geta dest in
       let (p2,len,i2) = geta len in
       let destType = get_tgttyp destArg in
       (addx i1 p1)
       @ (addx i2 p2)
       @ (addx i1 [PPtrUpperBound (destType, PlusPI, destArg, len)])

    | XRevBuffer (dest, xlen) ->
       let (p1, destArg, i1) = geta dest in
       let (p2, len, i2) = geta xlen in
       let destType = get_tgttyp destArg in
       (addx i1 p1)
       @ (addx i2 p2)
       @ (addx i1 [PPtrLowerBound (destType, MinusPI, destArg, len)])

    | XInitializedRange (dest, IndexSize (ArgNullTerminatorPos _)) ->
       let (p,destArg,i) = geta dest in
       let lenArg = CnApp ("ntp", [Some destArg],TInt (IInt, [])) in
       let destType = get_tgttyp destArg in
       addx i
         (p
          @ [PNullTerminated destArg;
	     PPtrUpperBound (destType, PlusPI, destArg, lenArg);
	     PInitializedRange (destArg, lenArg)])

    | XInitializedRange (dest, IndexSize (NumConstant c))
         when c#equal numerical_one ->
       let (p,destArg,i) = geta dest in
       addx i (p @ [PInitialized ((Mem destArg, NoOffset))])

    (* index-size length: a number of elements of the target type T. The
       length of PInitializedRange is a number of bytes, so it is
       len * sizeof(T) (exact; sizeof(T) as an expression if not constant). *)
    | XInitializedRange (dest, IndexSize len) ->
       let (p1,destArg,i1) = geta dest in
       let (p2,len,i2) = geta len in
       let destType = get_tgttyp destArg in
       let bytelen =
         match size_of_type env destType with
         | XConst (IntConst n) when n#equal numerical_one -> len
         | XConst (IntConst n) ->
            BinOp
              (Mult, len, Const (make_constant ~ik:IUInt n), TInt (IUInt, []))
         | _ -> BinOp (Mult, len, SizeOf destType, TInt (IULong, [])) in
       (addx i1 p1)
       @ (addx i2 p2)
       @ (addx i1
            [PPtrUpperBound (destType, PlusPI, destArg, len);
	     PInitializedRange (destArg, bytelen)])

    (* byte-size length: PPtrUpperBound with type char (see XBuffer above). *)
    | XInitializedRange (dest, ByteSize len) ->
       let (p1, destArg, i1) = geta dest in
       let (p2, len, i2) = geta len in
       (addx i1 p1)
       @ (addx i2 p2)
       @ (addx i1
            [PPtrUpperBound (TInt (IChar, []), PlusPI, destArg, len);
             PInitializedRange (destArg, len)])

    | XInitializedRange (dest, len) ->
       let (p1, destArg, i1) = geta dest in
       let (p2, len, i2) = geta len in
       let destType = get_tgttyp destArg in
       let typesize = size_of_type env destType in
       begin
         match typesize with
         | XConst (IntConst n) ->
            let tlen =
              BinOp
                (Div,
                 len,
                 Const (make_constant ~ik:IUInt n),
                 TInt (IUInt, [])) in
            (addx i1 p1)
            @ (addx i2 p2)
            @ (addx i1
                 [PPtrUpperBound (destType, PlusPI, destArg, tlen);
		  PInitializedRange (destArg, len)])
         |  _  ->
             (addx i1 p1)
             @ (addx i2 p2)
             @ (addx i1
                  [PPtrUpperBound (destType, PlusPI, destArg, len);
		   PInitializedRange (destArg, len)])
       end

    | XAllocationBase s ->
       let (p, a, i) = geta s in (addx i (p @ [PAllocationBase a]))

    | XNoOverlap (s1, s2) ->
       let (p1, a1, i1) = geta s1 in
       let (p2, a2, i2) = geta s2 in
       ((addx i1 p1) @ (addx i2 p2) @ (addx (i1 @ i2) [PNoOverlap (a1, a2)]))

    | XInputFormatString s ->
       let (p, a, i) = geta s in
       begin
         match i with
         | [index] ->
            let ((argc, fmtargs), pf) =
              get_formatargs_po env args index true in
            let pv = PVarArgs (a,argc,fmtargs) in
            (addx i (p @ [pv; PFormatString a]))
            @ (List.concat (List.map (fun (i,pl) -> addx [i] pl) pf))
         | _ ->
            let pf = PFormatString a in
            let pv = PVarArgs (a,-1,[]) in
            (addx i [pv; pf])
       end

    | XOutputFormatString s ->
       let (p,a,i) = geta s in
       begin
         match i with
         | [index] ->
            let ((argc,fmtargs),pf) = get_formatargs_po env args index false in
            let pv = PVarArgs (a, argc, fmtargs) in
            (addx i (p @ [pv; PFormatString a; PNoWriteConversion a])) @
              (List.concat (List.map (fun (i,pl) -> addx [i] pl) pf))
         | _ ->
            let pf = PFormatString a in
            let pv = PVarArgs (a, -1, []) in
            (addx i [pv; pf; PNoWriteConversion a])
       end
    | XRelationalExpr (op,s1,s2) ->
      let (p1,a1,i1) = geta s1 in
      let (p2,a2,i2) = geta s2 in
      ((addx i1 p1) @ (addx i2 p2) @
         (addx
            (i1 @ i2)
            [PValueConstraint (BinOp (op, a1, a2, TInt (IBool, [])))]))
    | _ -> []
  with
  | CCHFailure p ->
    begin
      ch_error_log#add "f-pre" (LBLOCK [p; current_loc_to_pretty loc]);
      []
    end


and create_po_precondition env
  (context:program_context_int)
  (fs:function_summary_t)
  (el:exp list)
  (loc:location) =
  let add pred pre ctxt =
    add_lib_proof_obligation pred loc ctxt fs.fs_fname pre in
  let get_name par =
    let (n, _) = (List.find (fun (_,i) -> i = par) fs.fs_params) in
    n in
  (* TBD: make use of precondition annotation *)
  List.iter (fun (pre, _) ->
    let parameters = get_xpredicate_parameters pre in
    let (_, args) = List.fold_left (fun (c,acc) e ->
      if List.mem c parameters then
	(c+1, (e, c, get_name c) :: acc)
      else
	(c+1, acc)) (1, []) el in
    let predicates = get_precondition_po_predicates env pre el context loc in
    match predicates with
    | [] ->
       (* add (PPre (pre,args)) context *)
       log_error_result
         ~tag:"create_po_precondition"
         ~msg:env#functionname
         __FILE__ __LINE__
         ["No representation for precondition "
          ^ (p2s (xpredicate_to_pretty pre))
          ^ "("
          ^ (String.concat
               ", "
               (List.map (fun (e, _, s) ->
                    (s ^ ":" ^ (p2s (exp_to_pretty e)))) args))
          ^ ")"]
    | _ ->
       List.iter (fun (ctxt,p) -> add p pre ctxt) predicates)
    fs.fs_preconditions


let rec create_po_stmtkind env (context:program_context_int) (k:stmtkind) =
  match k with
  | Instr l ->
     List.iteri
       (fun i instr -> create_po_instr env (context#add_instr i) instr) l

  | Return (e, loc) -> create_po_return env context e loc

  | ComputedGoto (e, loc) ->
     create_po_computed_goto env context e loc

  | If (e, thenblock, elseblock, loc) ->
     create_po_if env context e thenblock elseblock loc

  | Switch (e, b, _, loc) ->
     create_po_switch env context e b loc

  | Loop (b, loc, _, _) ->
     create_po_loop env context#add_loop b loc

  | Block b -> create_po_block env context b

  | Goto _
    | Break _
    | Continue _ -> ()

  | TryFinally _ ->
     pr_debug [
         STR "Proof obligations for TryFinally currently not supported"; NL]

  | TryExcept _ ->
     pr_debug [
         STR "Proof obligations for TryExcept currently not supported"; NL]


and create_po_instr env (context:program_context_int) (i:instr) =
  match i with
  | Set (lval,e,loc) -> create_po_assignment env context lval e loc
  | Call (optLval,e,el,loc) -> create_po_call env context optLval e el loc
  | Asm (_, templates, asmoutputs, asminputs, _, loc) ->
     let noutputs = List.length asmoutputs in
     let ninputs = List.length asminputs in
     begin
       chlog#add
         "assembly code"
         (LBLOCK [
              STR (String.concat "; " (List.map cd#get_string templates));
              STR " (outputs: ";
              INT noutputs;
              STR "; inputs: ";
              INT ninputs;
              STR ")"]);
       List.iter (fun (_, _, lval) ->
           create_po_lval env context#add_lhs lval loc) asmoutputs;
       List.iter (fun (_, _, exp) ->
           begin
             create_capture_pos loc context#add_rhs (fun an ->
                 if an#derived exp then Some (CA.CSAsmOperand, exp) else None);
             create_po_exp ~deref:true env context#add_rhs exp loc
           end) asminputs;
     end
  | VarDecl (vinfo, _) ->
     chlog#add
       "instruction primary proof obligation"
       (LBLOCK [
            STR "No suppoert yet for VLA (variable length arrays: ";
            STR vinfo.vname])

(* require valid lower and upper bound for global variables that are pointers,
   so these properties can be assumed when these variables are used; idem for
   field assignments.
   require validmem for all pointer values being assigned (similar to requiring
   validmem for function arguments.
   require null-termination for all pointer-to-char values being assigned.

   Require global memory (not stack-allocated) addresses for all pointers that are
   assigned to global variables or field expressions, as part of the inductive
   hypothesis that stack addresses do not escape their scope. Note that this
   requirement is too strong in general, since it may be okay to assign these
   values as long as they don't escape, but it seems good coding practice to
   enforce this anyway and is probably satisfied in the majority of cases.

   Note that it is not sound to assume that these values are still valid mem or
   null-terminated when they are used, because these are properties of the
   pointed-to object, which may be changed independently later by aliases.
*)
and create_po_assignment
  env (context:program_context_int) (lval:lval) (e:exp) (loc:location) =
  let add p context = add_proof_obligation p loc context in
  let is_field_assignment = is_field_offset (snd lval) in
  let fname = (get_current_function ()).svar.vname in
  let _ =
    match mk_assignment fname env loc context lval e with
    | Some a -> ignore (assigndictionary#index_assignment a)
    | _ -> () in

  let add_global_proof_obligations () =
    match TR.tmap fenv#get_type_unrolled (type_of_exp env e) with
    | Ok (TPtr (tgtTyp,_)) ->
      begin
	add (PLowerBound (tgtTyp, e)) context;
	add (PUpperBound (tgtTyp, e)) context;
	add (PValidMem e) context;
	(match tgtTyp with
	| TInt (IChar, _)
	| TInt (ISChar, _)
	| TInt (IUChar, _) -> add (PNullTerminated e) context
	| _ -> ())
      end
    | Ok _ -> ()
    | Error err ->
       log_error_result
         ~tag:"create_po_assignment"
         ~msg:env#functionname
         __FILE__ __LINE__
         [(String.concat "; " err);
          "Unable to determine type of expression "
          ^ (p2s (exp_to_pretty e))] in
  begin
    create_po_lval env context#add_lhs lval loc;
    create_po_exp ~deref:true env context#add_rhs e loc;
    create_capture_pos loc context (fun an ->
        if an#derived e && an#store_is_sink lval then
          Some (CA.CSStore lval, e)
        else
          None);
    (match TR.tmap fenv#get_type_unrolled (type_of_exp env e) with
     | Ok (TPtr _) ->  add  (PStackAddressEscape (Some lval,e)) context
     | Ok _ -> ()
     | Error err ->
       log_error_result
         ~tag:"create_po_assignment"
         ~msg:env#functionname
         __FILE__ __LINE__
         [(String.concat "; " err);
          "Unable to determine type of expression "
          ^ (p2s (exp_to_pretty e))]);
    if has_global_vars_in_exp env (Lval lval) || is_field_assignment then
      add_global_proof_obligations ();
  end

  (* Note: we cannot require global-mem for pointer arguments passed to
     function calls in general, because of the common practice of having
     local variables initialized by another function, e.g.
     int a
     initvar(&a)
   *)

and create_po_call env
  (context:program_context_int)
  (optLval:lval option)
  (e:exp)
  (el:exp list)
  (loc:location) =
  let fname = (get_current_function ()).svar.vname in
  let spomanager = proof_scaffolding#get_spo_manager fname in
  let fApi = proof_scaffolding#get_function_api fname in
  let add p context = add_proof_obligation p loc context in
  let add_library_call header vname vid =
    let _ = fApi#add_library_call header vname in
    let _ =
      if vname = "free" &&  global_contract#is_nofree then
        fApi#add_contract_condition_failure
          "nofree" ("@line " ^ (string_of_int loc.line)) in
    if function_summary_library#has_summary header vname then
      begin
        create_po_precondition
          env context (function_summary_library#get_summary vname) el loc;
        TR.tfold
          ~ok:(fun vinfo ->
            spomanager#add_direct_call
              loc context ~header:("lib:"^header) vinfo el)
          ~error:(fun err ->
            log_error_result
              ~tag:"create_po_call"
              ~msg:env#functionname
              __FILE__ __LINE__
              [(String.concat "; " err);
               "Unable to retrieve varinfo for variable " ^ vname
               ^ " with vid " ^ (string_of_int vid)])
          (env#get_varinfo_by_vid vid)
      end
    else if file_contract#has_function_contract vname then
      let fncontract = file_contract#get_function_contract vname in
      let xpreds = fncontract#get_preconditions in
      begin
        List.iter (fun xpred ->
            let ctxpl =
              get_precondition_po_predicates env xpred el context loc in
            List.iter (fun (ctxt, p) ->
                add_lib_proof_obligation p loc ctxt vname xpred) ctxpl) xpreds;
        TR.tfold
          ~ok:(fun vinfo -> spomanager#add_direct_call loc context vinfo el)
          ~error:(fun err ->
            log_error_result
              ~tag:"create_po_call"
              ~msg:env#functionname
              __FILE__ __LINE__
              [(String.concat "; " err);
               "Unable to retrieve varinfo for variable " ^ vname
               ^ " with vid " ^ (string_of_int vid)])
          (env#get_varinfo_by_vid vid)
      end
    else
      begin
	fApi#add_missing_summary (header ^ "/" ^ vname);
        TR.tfold
          ~ok:(fun vinfo ->
            spomanager#add_direct_call loc context ~header vinfo el)
          ~error:(fun err ->
            log_error_result
              ~tag:"create_po_call"
              ~msg:env#functionname
              __FILE__ __LINE__
              [(String.concat "; " err);
               "Unable to retrieve varinfo for variable " ^ vname
               ^ " with vid " ^ (string_of_int vid)])
          (env#get_varinfo_by_vid vid)
      end in
  begin
    (match optLval with
    | Some lval ->
       begin
         create_po_lval env context#add_lhs lval loc;
         create_capture_pos loc context (fun an ->
             match an#call_result_sink lval e el with
             | Some (j, a) -> Some (CA.CSStoreResult (lval, e, j), a)
             | None -> None)
       end
    | _ -> () );
    (match e with
      Lval (Var (vname, vid), NoOffset) ->
	if fenv#has_external_header vname then
	  let header = fenv#get_external_header vname in
          add_library_call header vname vid
	else if function_summary_library#has_builtin_summary vname then
          add_library_call "builtins" vname vid
        else
          let _ =
            (* call to an exported function defined in this file: its
               declared preconditions are part of the interface of the
               module, checked by primary proof obligations at every call
               site (as at the call sites in the other files and modules,
               where the function is external); the corresponding call-site
               supporting proof obligations are not created (python,
               CFunctionCallsiteSPOs.update) *)
            if file_contract#is_exported_function vname
               && file_contract#has_function_contract vname then
              let fncontract = file_contract#get_function_contract vname in
              List.iter (fun xpred ->
                  let ctxtpl =
                    get_precondition_po_predicates env xpred el context loc in
                  List.iter (fun (ctxt, p) ->
                      add_lib_proof_obligation p loc ctxt vname xpred) ctxtpl)
                fncontract#get_preconditions in
	  TR.tfold
            ~ok:(fun vinfo -> spomanager#add_direct_call loc context vinfo el)
            ~error:(fun err ->
              log_error_result
                ~tag:"create_po_call"
                ~msg:env#functionname
                __FILE__ __LINE__
                [(String.concat "; " err);
                 "Unable to retrieve varinfo for variable " ^ vname
                 ^ " with vid " ^ (string_of_int vid)])
            (env#get_varinfo_by_vid vid)
    | _ ->
      begin
	create_po_exp ~deref:true env context#add_ftarget e loc;
        spomanager#add_indirect_call loc context e el;
      end);
    (List.iteri (fun i x ->
         let newcontext = context#add_arg (i+1) in
         begin
	   create_po_exp ~deref:true env newcontext x loc;
           create_capture_pos loc newcontext (fun an ->
               if an#derived x then
                 Some (CA.CSCallArgument (e, i + 1), x)
               else
                 None);
	   (match TR.tmap fenv#get_type_unrolled (type_of_exp env x) with
	    | Ok (TPtr (tgtTyp, _)) ->
	       begin
	         add (PValidMem x) newcontext;
                 add (PInScope x) newcontext;
	         add (PLowerBound (tgtTyp,x)) newcontext;
	         add (PUpperBound (tgtTyp,x)) newcontext
	       end
	    | Ok _ -> ()
            | Error err ->
               log_error_result
                 ~tag:"create_po_call"
                 ~msg:env#functionname
                 __FILE__ __LINE__
                 [(String.concat "; " err);
                  "Unable to determine type of expression "
                  ^ (p2s (exp_to_pretty x))])
         end) el)
  end

(* Note: may have to create an additional upper-bound proof obligation for
   pointer return types, as the result of pointer arithmetic is allowed to
   be one beyond the upper-bound of a buffer, but we assume within bounds
   for the receiving function
*)
and create_po_return
    env (context:program_context_int) (e:exp option) (loc:location) =
  let add p = add_proof_obligation p loc context#add_return in
  let fname = (get_current_function ()).svar.vname in
  let spomanager = proof_scaffolding#get_spo_manager fname in
  let _ = spomanager#add_return loc context#add_return e in
  (* the postconditions of an exported function are guarantees of the
     module: primary proof obligations (the return-site supporting proof
     obligations are not created for this function, see
     returnsite_manager_t#create_contract_proof_obligations) *)
  let _ =
    if file_contract#is_exported_function fname
       && file_contract#has_function_contract fname then
      List.iter (fun post ->
          match post with
          | XTainted _ -> ()
          | _ ->
             TR.tfold
               ~ok:(fun pred ->
                 add_guarantee_proof_obligation
                   pred loc context#add_return post)
               ~error:(fun err ->
                 log_error_result
                   ~tag:"create_po_return: guarantee"
                   ~msg:fname
                   __FILE__ __LINE__
                   ((p2s (xpredicate_to_pretty post)) :: err))
               (contract_postcondition_to_po_predicate
                  ~returnexp:e env
                  (file_contract#get_function_contract fname)
                  #get_error_postconditions
                  post))
        (file_contract#get_function_contract fname)#get_postconditions in
  match e with
  | Some x ->
     begin
       create_po_exp ~deref:true env context#add_return x loc;
       create_capture_pos loc context#add_return (fun an ->
           if an#derived x then Some (CA.CSReturn, x) else None);
       (match type_of_exp env x with
        (* require return of valid (if non-null) pointer *)
        | Ok (TPtr (tt, _)) ->
	   begin
	     add (PValidMem x);
	     add (PInScope x);
             (* cannot return local stack address *)
             add (PStackAddressEscape (None, x));
	     add (PLowerBound (tt,x));
	     add (PUpperBound (tt,x))
	   end
        | Ok _ -> ()
        | Error err ->
           log_error_result
             ~tag:"create_po_return"
             ~msg:env#functionname
             __FILE__ __LINE__
             [(String.concat "; " err);
              "Unable to determine type for expression "
              ^ (p2s (exp_to_pretty x))])
     end
  | _ -> ()


and create_po_computed_goto
    env (context:program_context_int) (e:exp) (loc:location) =
  create_po_exp env context#add_goto e loc


and create_po_if env
  (context:program_context_int)
  (e:exp)
  (tb:block)
  (eb:block)
  (loc:location) =
  begin
    create_po_exp env context#add_if_expr e loc;
    create_po_block env context#add_if_then tb;
    create_po_block env context#add_if_else eb
  end


and create_po_switch
  env
  (context:program_context_int)
  (e:exp)
  (b:block)
  (loc:location) =
  begin
    create_po_exp env context#add_switch_expr e loc;
    create_po_block env context b
  end


and create_po_loop env (context:program_context_int) (b:block) (_loc:location) =
  create_po_block env context b


and create_po_stmt env (context:program_context_int) (s:stmt) =
  create_po_stmtkind env context s.skind


and create_po_block env (context:program_context_int) (b:block) =
  List.iter (fun s -> create_po_stmt env (context#add_stmt s.sid) s) b.bstmts


let create_contract_proof_obligations () =
  let fname = (get_current_function ()).svar.vname in
  let spomanager = proof_scaffolding#get_spo_manager fname in
  spomanager#create_contract_proof_obligations


let create_proof_obligations ?(createppos=true) (f:fundec) =
  begin
    set_create_ppos createppos;
    (if not createppos then chlog#add "no ppos created" (STR f.svar.vname));
    set_current_function f;
    (* return-site postconditions are instantiated with the initial value of
       formals that may be modified (CCHPOPredicate.
       contract_postcondition_to_po_predicate) *)
    CCHUnmodifiedFormals.record_unmodified_formals f;
    reset_missing_summaries ();
    set_capture_analyses f;
    create_po_block f.sdecls (mk_program_context ()) f.sbody;
    check_capture_proof_obligations ();
    create_contract_proof_obligations ()
  end
