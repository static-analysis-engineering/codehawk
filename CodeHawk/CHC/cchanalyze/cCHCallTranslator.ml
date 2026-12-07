(* =============================================================================
   CodeHawk C Analyzer
   Author: Henny Sipma
   ------------------------------------------------------------------------------
   The MIT License (MIT)

   Copyright (c) 2005-2020 Kestrel Technology LLC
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
open CHLanguage
open CHNumerical
open CHPretty

(* chutil *)
open CHLogger
open CHNestedCommands
open CHTraceResult
open CHPrettyUtil

(* xprlib *)
open Xprt
open XprTypes
open XprToPretty
open XprUtil

(* cchlib *)
open CCHBasicTypes
open CCHBasicUtil
open CCHContext
open CCHExternalPredicate
open CCHFunctionSummary
open CCHLibTypes
open CCHTypesToPretty
open CCHTypesUtil
open CCHUtilities

(* cchpre *)
open CCHInvariantFact
open CCHPreTypes
open CCHProofScaffolding

(* cchanalyze *)
open CCHAnalysisTypes
open CCHCommand

module H = Hashtbl
module TR = CHTraceResult


let (let*) x f = CHTraceResult.tbind f x


let cd = CCHDictionary.cdictionary
let fenv = CCHFileEnvironment.file_environment

let x2p = xpr_formatter#pr_expr
let p2s = pretty_to_string
let x2s x = p2s (x2p x)

let eloc (line: int): string = __FILE__ ^ ":" ^ (string_of_int line)
let elocm (line: int): string = (eloc line) ^ ": "


let is_assert_fail_function fname =  fname = "__assert_fail"


let is_library_function (fname:string): bool =
  if CCHDeclarations.cdeclarations#has_varinfo_by_name fname then
    TR.tfold
      ~ok:(fun varinfo ->
        (* starts with '/' ? *)
        match String.index_opt varinfo.vdecl.file '/' with
        | Some i -> i = 0
        | _ -> false)
      ~error:(fun err ->
        begin
          log_error_result
            ~tag:"is_library_function"
            __FILE__ __LINE__
            [String.concat ", " err];
          false
        end)
      (CCHDeclarations.cdeclarations#get_varinfo_by_name fname)
  else
    false

let get_function_summary (fname:string) =
    if fenv#has_external_header fname then
      let header = fenv#get_external_header fname in
      if function_summary_library#has_summary header fname then
        Some (function_summary_library#get_summary fname)
      else
        None
    else if function_summary_library#has_builtin_summary fname then
      Some (function_summary_library#get_summary fname)
    else
      None


(* The postconditions and error postconditions declared for an external
   function (declared, not defined in this file) by its attributes or a
   contract file (CCHFileContract): e.g., __chkc_post__ with an error
   discriminator chkc_error_returns_* . Of the contract of a function
   defined in this file only the postconditions that are checked at its
   return statements in the success outcome are used (with the error
   discriminator): out-parameter relational postconditions. *)
let contract_postconditions (callee: string):
      (annotated_xpredicate_t list * annotated_xpredicate_t list) =
  let defined =
    List.exists (fun (v: varinfo) -> v.vname = callee)
      fenv#get_application_functions in
  if CCHFileContract.file_contract#has_function_contract callee then
    let fc = CCHFileContract.file_contract#get_function_contract callee in
    let annotate l = List.map (fun p -> (p, NoAnnotation)) l in
    if not defined then
      (annotate fc#get_postconditions, annotate fc#get_error_postconditions)
    else
      (* for a function defined in this file: its out-parameter relational
         postconditions, ( *arg_n).f op t, which are checked at its return
         sites in the success outcome
         (CCHPOPredicate.contract_postcondition_to_po_predicate), with the
         error discriminator that defines that outcome *)
      let outparamrel =
        List.filter (fun p ->
            match p with
            | XRelationalExpr (_, ArgAddressedValue _, _) -> true
            | _ -> false) fc#get_postconditions in
      match outparamrel with
      | [] -> ([], [])
      | _ -> (annotate outparamrel, annotate fc#get_error_postconditions)
  else
    ([], [])


let get_postconditions
      (caller:string)
      (callee:string option)
      (context:program_context_int):
      (annotated_xpredicate_t list * annotated_xpredicate_t list) =
  match callee with
  | Some callee ->
     begin
       match get_function_summary callee with
       | Some fs -> (fs.fs_postconditions, fs.fs_error_postconditions)
       | _ ->
          if proof_scaffolding#has_direct_callsite caller context then
            let directcallsite =
              proof_scaffolding#get_direct_callsite caller context in
            let (cposts, cerrposts) = contract_postconditions callee in
            (directcallsite#get_postassumes @ cposts, cerrposts)
          else if proof_scaffolding#has_indirect_callsite caller context then
            let indirectcallsite =
              proof_scaffolding#get_indirect_callsite caller context in
            (indirectcallsite#get_postassumes,[])
          else
            begin
              ch_error_log#add
                "no callsite"
                (LBLOCK [
                     STR "Caller: "; STR caller; STR "; callee: "; STR callee]);
              ([], [])
            end
     end
  | _ ->
     if proof_scaffolding#has_indirect_callsite caller context then
       let indirectcallsite =
         proof_scaffolding#get_indirect_callsite caller context in
       (indirectcallsite#get_postassumes,[])
     else
       begin
         ch_error_log#add
           "no callsite"
           (LBLOCK [
                STR "Caller: "; STR caller; STR "; context: "; context#toPretty]);
         ([], [])
       end


(* The integer value of an argument expression that is a constant
   (integer, character, or enumeration constant, possibly negated or cast),
   if it is representable in every type it is cast to (casts that change the
   value are not modeled); None otherwise. *)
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
         if v#geq (CCHTypesUtil.get_safe_lowerbound ik)
            && v#leq (CCHTypesUtil.get_safe_upperbound ik) then
           Some v
         else
           None
      | _ -> None)
  | _ -> None


(* The postconditions of a call with arguments [args]: a conditional
   postcondition (XConditional) is replaced by its predicate if its guard
   holds for the arguments (e.g., arg_n == C for a constant argument C), and
   removed otherwise. *)
let resolve_postconditions
      (args: exp list)
      ((pcs, epcs): annotated_xpredicate_t list * annotated_xpredicate_t list) =
  let resolve l =
    List.filter_map (fun (pc, a) ->
        match CCHExternalPredicate.resolve_xconditionals
                ~intvalue:constant_arg_value args [pc] with
        | [p] -> Some (p, a)
        | _ -> None) l in
  (resolve pcs, resolve epcs)


(* Side effects of a call: the summary's side effects (memory effects), or the
   call site's side-effect assumptions. Call-site post-assumptions are
   postconditions and are not read here (see get_postconditions). *)
let get_all_sideeffects
      (caller:string)
      (callee:string option)
      (context:program_context_int):annotated_xpredicate_t list =
  match callee with
  | Some callee ->
     begin
       match get_function_summary callee with
       | Some fs -> fs.fs_sideeffects
       | _ ->
          if proof_scaffolding#has_direct_callsite caller context then
            let directcallsite =
              proof_scaffolding#get_direct_callsite caller context in
            directcallsite#get_sideassumes
          else if proof_scaffolding#has_indirect_callsite caller context then
            let indirectcallsite =
              proof_scaffolding#get_indirect_callsite caller context in
            indirectcallsite#get_sideassumes
          else
            begin
              ch_error_log#add
                "no callsite"
                (LBLOCK [
                     STR "Caller: "; STR caller; STR "; callee: "; STR callee]);
              []
            end
     end
  | _ ->
     if proof_scaffolding#has_indirect_callsite caller context then
       let indirectcallsite =
         proof_scaffolding#get_indirect_callsite caller context in
       indirectcallsite#get_sideassumes
     else
       begin
         ch_error_log#add
           "no callsite"
           (LBLOCK [
                STR "Caller: "; STR caller; STR "; context: "; context#toPretty]);
         []
       end


(* Captures are excluded: they constrain the provenance of the arguments, not
   the state after the call, and their presence must not turn an empty list
   of side effects (arguments abstracted by the translators) into a non-empty
   one (only the listed effects applied). *)
let get_sideeffects
      (caller:string)
      (callee:string option)
      (context:program_context_int):annotated_xpredicate_t list =
  List.filter (fun (p, _) -> match p with XCaptures _ -> false | _ -> true)
    (get_all_sideeffects caller callee context)


(* Memory variables of [memref] that overlap with the region at [regionoff] *)
let memory_variables_in_region
      (env: c_environment_int)
      (memref: memory_reference_int)
      (regionoff: offset): variable_t list =
  List.filter (fun mv ->
      let (mref, moff) = env#get_memory_variable mv in
      mref#index = memref#index && offsets_overlap moff regionoff)
    env#get_memory_variables


(* The argument written by a block-write side effect on parameter [n] of a
   library summary, or None if the write has no effect on the program's
   memory: the call has no such argument (an optional parameter of a
   variadic function, e.g., ioctl or fcntl), the argument is a null pointer
   constant (e.g., strtol (s, NULL, 10), time (NULL)), or it is not a pointer
   (fcntl (fd, F_SETFL, flags)); casts are stripped for the latter two tests.
   Without this filter the dereference of such an argument translates to a
   temporary and all memory variables are abstracted. *)
let block_write_arg
      (env: c_environment_int) (args: exp list) (n: int): exp option =
  let rec strip_casts e = match e with CastE (_, e') -> strip_casts e' | _ -> e in
  match List.nth_opt args (n - 1) with
  | None -> None
  | Some arg ->
     match strip_casts arg with
     | Const (CInt (i64, _, _)) when Int64.compare i64 Int64.zero = 0 -> None
     | e ->
        match type_of_exp env#get_fdecls e with
        | Ok t ->
           (match fenv#get_type_unrolled t with
            | TPtr _ | TArray _ -> Some arg
            | _ -> None)
        | Error _ -> Some arg


(* Memory variables of the object denoted by region symbol [s] (a pointer
   value in the symbolic pointer-set domain): all memory variables of the
   stack or global variable that is the base of the region (the offset is not
   known). Null and external regions (pointers to external memory, covered by
   the assumptions on external memory) and string literals have none. For a
   symbol that is not a known region, all stack memory variables are
   returned. *)
let memory_variables_of_region_sym
      (env: c_environment_int) (s: symbol_t): variable_t list =
  let memregmgr = env#get_variable_manager#memregmgr in
  let stack_memory_variables () =
    List.filter (fun mv ->
        (env#get_memory_reference mv)#is_stack_reference)
      env#get_memory_variables in
  let region =
    try Some (memregmgr#get_memory_region s#getSeqNumber)
    with CCHFailure _ -> None in
  match region with
  | None -> stack_memory_variables ()
  | Some r ->
     match r#get_memory_base with
     | CNull _ | CBaseVar _ | CStringLiteral _ -> []
     | CStackAddress v | CGlobalAddress v ->
        let seqnr = v#getName#getSeqNumber in
        List.filter (fun mv ->
            match (env#get_memory_reference mv)#get_base with
            | CStackAddress w | CGlobalAddress w ->
               w#getName#getSeqNumber = seqnr
            | _ -> false) env#get_memory_variables
     | CUninterpreted _ -> stack_memory_variables ()


(* Memory variables that a callee may write through argument [arg] when no
   side effects are known for that argument: the memory variables
   of the region addressed by the argument, that is, the addressed
   (sub-)object, or the enclosing array if the argument points to an array
   element, including all their sub-objects (fields, array elements). Casts
   are stripped, so that (void * )&x and (void * )buf are recognized; a
   pointer-valued argument whose value is a known memory address (p = &x;
   f(p)) is treated likewise. If the addressed object cannot be determined (the
   lhs translates to a temporary) all memory variables are returned; the same
   for the address of a function (a callback may write any memory). A pointer
   argument with an external target (e.g., a pointer parameter) yields the
   memory variables with that external base.
   The result also includes the variables that may alias any of these
   (env#get_alias_variables): a write through q may change p->f if p and q 
   may alias. *)
let rec arg_written_memory_variables
      (env: c_environment_int)
      (exp_translator: exp_translator_int)
      (context: program_context_int)
      (arg: exp): variable_t list =
  let region = arg_written_region_variables env exp_translator context arg in
  (* the callee accesses the object as characters (memset, memcpy, read,
     ...), which may change an object of any type (C11 6.5p7) *)
  let chartype = TInt (IUChar, []) in
  let aliases =
    List.concat_map (fun v ->
        if v#isTmp then [] else env#get_alias_variables ~lvaltype:chartype v)
      region in
  List.fold_left (fun acc v ->
      if List.exists (fun w -> w#equal v) acc then acc else acc @ [v])
    region aliases


and arg_written_region_variables
      (env: c_environment_int)
      (exp_translator: exp_translator_int)
      (context: program_context_int)
      (arg: exp): variable_t list =
  let rec strip_casts e = match e with CastE (_, e') -> strip_casts e' | _ -> e in
  let region_of_memory_variable (v: variable_t) =
    let (memref, off) = env#get_memory_variable v in
    memory_variables_in_region env memref (reachable_region_offset off) in
  let region_of_memory_address (v: variable_t) =
    let (memref, off) = env#get_memory_address v in
    memory_variables_in_region env memref (reachable_region_offset off) in
  let of_object_var (v: variable_t) =
    if v#isTmp then
      env#get_unknown_write_variables
    else if env#is_memory_variable v then
      region_of_memory_variable v
    else if env#is_memory_address v then
      region_of_memory_address v
    else
      [v] in
  let is_pointer_typed e =
    match type_of_exp env#get_fdecls e with
    | Ok t ->
       (match fenv#get_type_unrolled t with TPtr _ -> true | _ -> false)
    | _ -> false in
  let is_function_lval lval =
    match type_of_lval env#get_fdecls lval with
    | Ok t -> (match fenv#get_type_unrolled t with TFun _ -> true | _ -> false)
    | _ -> false in
  match strip_casts arg with
  | AddrOf lval when is_function_lval lval -> env#get_unknown_write_variables
  | AddrOf lval | StartOf lval ->
     of_object_var (exp_translator#translate_lhs context lval)
  | e when is_pointer_typed e ->
     (match exp_translator#translate_exp context e with
      | XVar v
        | XOp ((XPlus | XMinus), [XVar v; _]) when env#is_memory_address v ->
         region_of_memory_address v
      | XConst (SymSet syms) ->
         (* symbolic pointer-set domain: the regions the pointer may point to *)
         List.concat_map (memory_variables_of_region_sym env) syms
      | XConst _ -> []
      | XVar v
        | XOp ((XPlus | XMinus), [XVar v; _])
           when env#is_initial_value v || env#is_function_return_value v ->
         (* external memory: the memory variables with base v *)
         let seqnr = v#getName#getSeqNumber in
         List.filter (fun mv ->
             match (env#get_memory_reference mv)#get_base with
             | CBaseVar (bv, _) -> bv#getName#getSeqNumber = seqnr
             | _ -> false) env#get_memory_variables
      | _ ->
         (* Unknown target (e.g., in the first round, before facts on the
            pointer value are available): the pointer may hold the address
            of any address-taken local variable. Facts accumulate over
            rounds, so every round must be sound by itself. *)
         List.filter (fun mv ->
             (env#get_memory_reference mv)#is_stack_reference)
           env#get_memory_variables)
  | _ -> []


(* ABSTRACT_VARS command (as a list of zero or one commands) for the object
   addressed by argument [arg], see arg_written_memory_variables. [context] is
   the (cfg) context of the call, where the facts on the argument values
   before the call are recorded. *)
let arg_written_abstract
      (env: c_environment_int)
      (exp_translator: exp_translator_int)
      (context: program_context_int)
      (arg: exp) =
  match arg_written_memory_variables env exp_translator context arg with
  | [] -> []
  | vars ->
     let _ =
       log_diagnostics_result
         ~tag:"abstract memory variables"
         ~msg:env#get_functionname
         __FILE__ __LINE__
         ((p2s (exp_to_pretty arg))
          :: (List.map (fun v -> p2s v#toPretty) vars)) in
     [make_c_cmd (ABSTRACT_VARS vars)]


(* ABSTRACT_VARS commands for the objects addressed by all [args]. *)
let arg_written_abstracts
      (env: c_environment_int)
      (exp_translator: exp_translator_int)
      (context: program_context_int)
      (args: exp list) =
  List.concat_map (arg_written_abstract env exp_translator context) args


(* true if one of the arguments is the address of a function (a callback) *)
let has_function_address_arg (env: c_environment_int) (args: exp list): bool =
  let rec strip_casts e = match e with CastE (_, e') -> strip_casts e' | _ -> e in
  List.exists (fun arg ->
      match strip_casts arg with
      | AddrOf lval ->
         (match type_of_lval env#get_fdecls lval with
          | Ok t ->
             (match fenv#get_type_unrolled t with TFun _ -> true | _ -> false)
          | _ -> false)
      | _ -> false) args


(* Names of the global variables whose value is protected across a call to
   [callee] by a contract: globals declared const in the global-variable
   contracts, and globals that the callee preserves according to its
   postconditions (XPreservesValue, a postcondition; it protects
   only if it holds on both the normal and the error path). *)
let protected_globals
      (caller: string)
      (callee: string option)
      (context: program_context_int): string list =
  let const_globals =
    List.filter_map (fun gvar ->
        if gvar#is_const then Some gvar#get_name else None)
      CCHFileContract.file_contract#get_globalvar_contracts in
  let preserved (l: annotated_xpredicate_t list) =
    List.filter_map (fun (p, _) ->
        match p with
        | XPreservesValue (ArgValue (ParGlobal name, ArgNoOffset)) -> Some name
        | _ -> None) l in
  let callee_preserved =
    match callee with
    | None -> []
    | Some _ ->
       let (post, errpost) = get_postconditions caller callee context in
       match errpost with
       | [] -> preserved post
       | _ ->
          let errpreserved = preserved errpost in
          List.filter (fun n -> List.mem n errpreserved) (preserved post) in
  const_globals @ callee_preserved


(* The callee modifies nothing (XFunctional, a memory effect),
   according to its side effects only. Attribute-derived side effects of
   declarations (GCC const/pure) are not used until the dependency can be
   recorded (#78 step 4). *)
let declared_functional
      (env: c_environment_int)
      (callee: string option)
      (context: program_context_int): bool =
  match callee with
  | Some _ ->
     List.exists (fun (p, _) -> p = XFunctional)
       (get_sideeffects env#get_functionname callee context)
  | None -> false


(* Global variables are accessible to every function, so a call
   may modify any global, whether or not its address is taken, unless a
   contract protects it (see protected_globals). Returns the ABSTRACT_VARS
   command (as a list of zero or one commands) for the variables representing
   the unprotected globals. A library function with a summary is trusted to
   have only the side effects listed in its summary (library code cannot name
   the program's globals), unless it receives a callback. A callee declared
   functional (modifies nothing) by its side effects modifies no global. *)
let global_abstracts
      (env: c_environment_int)
      (callee: string option)
      (context: program_context_int)
      (args: exp list) =
  let summarized_library_call =
    match callee with
    | Some fname ->
       (match get_function_summary fname with Some _ -> true | None -> false)
    | None -> false in
  if (summarized_library_call && not (has_function_address_arg env args))
     || declared_functional env callee context then
    []
  else
    let protected = protected_globals env#get_functionname callee context in
    match List.filter (fun (name, _) -> not (List.mem name protected))
            env#get_global_state_variables with
    | [] -> []
    | l ->
       let vars = List.map snd l in
       let _ =
         log_diagnostics_result
           ~tag:"abstract global variables"
           ~msg:env#get_functionname
           __FILE__ __LINE__
           ((match callee with Some f -> "callee: " ^ f | None -> "unknown callee")
            :: (List.map (fun v -> p2s v#toPretty) vars)) in
       [make_c_cmd (ABSTRACT_VARS vars)]


(* A callee can change memory that it does not receive as an argument: memory
   reached through pointer parameters, return values or pointers stored in
   memory (external memory), and locals whose address escaped (stored in
   memory or passed to an earlier call). Returns the ABSTRACT_VARS command (as
   a list of zero or one commands) for these variables
   (c_environment#get_call_frame_variables); globals are handled by
   global_abstracts. Not abstracted for a library function with a summary
   (trusted to have only the listed side effects) unless it receives a
   callback, nor for a callee declared functional (modifies nothing) by its
   side effects. To be applied before the
   recorded side effects of the call, so that these are not overwritten.
   Remaining gap: a summarized library function that writes through pointers
   stored in an argument (inflate: strm->next_out) cannot express this. *)
let frame_abstracts
      (env: c_environment_int)
      (callee: string option)
      (context: program_context_int)
      (args: exp list) =
  let summarized_library_call =
    match callee with
    | Some fname ->
       (match get_function_summary fname with Some _ -> true | None -> false)
    | None -> false in
  if declared_functional env callee context then
    []
  else if summarized_library_call && not (has_function_address_arg env args) then
    (* The summary lists the effects of the call on the memory it receives,
       but not on the library's own static storage: the result of an earlier
       call to localtime, gmtime, ctime, asctime (C11 7.27.3p1), getenv
       (7.22.4.6p4), strerror (7.24.6.2p4), ... may be overwritten. The
       memory variables based on a value returned by a summarized library
       function are abstracted, unless that function returns new memory
       (malloc, calloc, strdup, ...), which is not shared. *)
    let returns_new_memory (fname: string) =
      match get_function_summary fname with
      | Some fs ->
         List.exists (fun (p, _) ->
             match p with
             | XNewMemory ReturnValue | XHeapAddress ReturnValue
               | XAllocationBase ReturnValue -> true
             | _ -> false) fs.fs_postconditions
      | None -> false in
    let library_result_memory =
      List.filter (fun mv ->
          match (env#get_memory_reference mv)#get_base with
          | CBaseVar (bv, _) when env#is_function_return_value bv ->
             (try
                let callee = (env#get_callvar_callee bv).vname in
                Option.is_some (get_function_summary callee)
                && not (returns_new_memory callee)
              with _ -> true)
          | _ -> false) env#get_memory_variables in
    match library_result_memory with
    | [] -> []
    | vars ->
       let _ =
         log_diagnostics_result
           ~tag:"abstract library result memory"
           ~msg:env#get_functionname
           __FILE__ __LINE__
           ((match callee with Some f -> "callee: " ^ f | None -> "")
            :: (List.map (fun v -> p2s v#toPretty) vars)) in
       [make_c_cmd (ABSTRACT_VARS vars)]
  else
    match env#get_call_frame_variables with
    | [] -> []
    | vars ->
       let _ =
         log_diagnostics_result
           ~tag:"abstract call frame variables"
           ~msg:env#get_functionname
           __FILE__ __LINE__
           ((match callee with Some f -> "callee: " ^ f | None -> "unknown callee")
            :: (List.map (fun v -> p2s v#toPretty) vars)) in
       [make_c_cmd (ABSTRACT_VARS vars)]


(* Commands for a call to an unknown function (an unresolved indirect call):
   the lhs, the regions addressed by the arguments, the call frame variables
   (external memory, escaped locals) and all unprotected globals are
   abstracted. *)
let unknown_call_abstracts
      (env: c_environment_int)
      (exp_translator: exp_translator_int)
      (context: program_context_int)
      (lhs: lval option)
      (args: exp list) =
  let lhsabstracts =
    match lhs with
    | None -> []
    | Some lval ->
       arg_written_abstract env exp_translator context (AddrOf lval) in
  lhsabstracts
  @ (arg_written_abstracts env exp_translator context args)
  @ (frame_abstracts env None context args)
  @ (global_abstracts env None context args)


let make_range_assert env (v:variable_t) (lb:numerical_t) (ub:numerical_t) =
  let tmpProvider = (fun () -> env#mk_num_temp) in
  let cstProvider = (fun (n:numerical_t) -> env#mk_num_constant n) in
  let lbx = XOp (XGe, [XVar v; num_constant_expr lb]) in
  let ubx = XOp (XLe, [XVar v; num_constant_expr ub])  in
  let (lbcode,bLbExp) = xpr2boolexpr tmpProvider cstProvider lbx in
  let (ubcode,bUbExp) = xpr2boolexpr tmpProvider cstProvider ubx in
  [lbcode;
   ubcode;
   make_c_cmd (make_assert bLbExp);
   make_c_cmd  (make_assert bUbExp)]


let call_does_not_return
      (caller:string) (callee:string option) (context:program_context_int) =
  let (post, _) = get_postconditions caller callee context in
  List.exists (fun (p, _) -> match p with XFalse -> true | _ -> false) post


let is_writes_errno = function XWritesErrno, _ -> true | _ -> false
let is_not_writes_errno x = not (is_writes_errno x)
let has_writes_errno = List.exists is_writes_errno

let disjoint (p : annotated_xpredicate_t) (q : annotated_xpredicate_t) =
  let int_of_ret op c =
    match op with
    | Eq -> CHIntervals.mkInterval c c
    | Lt -> new CHIntervals.interval_t CHBounds.minus_inf_bound (CHBounds.bound_of_num (c#sub numerical_one))
    | Le -> new CHIntervals.interval_t CHBounds.minus_inf_bound (CHBounds.bound_of_num c)
    | Gt -> new CHIntervals.interval_t (CHBounds.bound_of_num (c#add numerical_one)) CHBounds.plus_inf_bound
    | Ge -> new CHIntervals.interval_t (CHBounds.bound_of_num c) CHBounds.plus_inf_bound
    | _ -> CHIntervals.topInterval
  in

  match fst p, fst q with
  | XNull ReturnValue, XNotNull ReturnValue -> true

  | XRelationalExpr (op, ReturnValue, NumConstant v),
    XRelationalExpr (op', ReturnValue, NumConstant v') ->
    let pi = int_of_ret op v in
    let qi = int_of_ret op' v' in
    pi#getMax#lt qi#getMin || qi#getMax#lt pi#getMin
  | _ -> false

class num_call_translator_t
        (env:c_environment_int)
        (orakel:orakel_int)
        (exp_translator:exp_translator_int):call_translator_int =
object (self)

  val mutable context = mk_program_context ()
  val fdecls = env#get_fdecls
  val mutable location = unknown_location

  method translate
           (ctxt: program_context_int)
           (loc: location)
           (lhs: lval option)
           (f: exp)
           (args: exp list): c_cmd_t list traceresult =
    let _ = context <- ctxt in
    let _ = location <- loc in
    match f with
    | Lval (Var (fname, fvid), NoOffset) ->
       self#translate_known_call lhs fname fvid args
    | Lval (Mem e, NoOffset) ->
       self#translate_indirect_deref_call lhs e args
    | _ ->
       self#translate_indirect_call lhs f args

  method private translate_known_call
                   (lhs: lval option)
                   (fname: string)
                   (fvid: int)
                   (args: exp list): c_cmd_t list traceresult =
    if call_does_not_return env#get_functionname (Some fname) context then
      let _ =
        chlog#add
          "call does not return (numerical)"
          (LBLOCK [STR env#get_functionname; STR ": "; STR fname]) in
      Ok ([make_c_cmd (ASSERT FALSE)])
    else
      let tmpProvider = fun () -> env#mk_num_temp in
      let cstProvider = fun (n:numerical_t) -> env#mk_num_constant n in

      let* vinfo = fdecls#get_varinfo_by_vid fvid in
      let fnargs = List.map (exp_translator#translate_exp context) args in
      let fnxargs = List.map (orakel#get_external_value context) fnargs in
      let frVar = env#mk_function_return_value location context vinfo fnxargs in
      let rangeconstraints =
        match vinfo.vtype  with
        | TFun ((TInt (IChar, _)), _, _, _) | TFun ((TInt (ISChar, _)), _, _, _) ->
           let _ =
             chlog#add "return value range constraint" (LBLOCK [STR fname]) in
           (make_range_assert env  frVar (mkNumerical (-128)) (mkNumerical 127))
        | _ -> [] in
      let* returntype =
        match fenv#get_type_unrolled vinfo.vtype with
        | TFun (ty, _, _, _) -> Ok ty
        | _ ->
           Error [(elocm __LINE__) ^ "num_translator:translate_known_call";
                  "Unexpected type for function variable: " ^ fname
                  ^ ": " ^ (p2s (typ_to_pretty vinfo.vtype))] in
      let argassigns =
        List.map (fun x ->
            let tmp = env#mk_num_temp in
            let (rhscode,numexp) = xpr2numexpr tmpProvider cstProvider x in
            let assign = make_c_cmd (ASSIGN_NUM (tmp,numexp)) in
            (tmp, [rhscode; assign])) fnargs in
      let argtmpvars = List.map fst argassigns in
      (* the values of the arguments at the call: postconditions that relate
         the return value to an argument value (return == arg n) refer to
         these, not to the argument expressions, whose variables (globals,
         address-taken locals) may be changed by the call *)
      let argvals = List.map (fun v -> XVar v) argtmpvars in
      let argassigns = List.concat (List.map snd argassigns) in
      let callop =
        make_c_cmd
          (OPERATION
             { op_name = new symbol_t ~atts:[fname] "call";
               op_args =
                 List.map (fun v -> (v#getName#getBaseName, v, READ))
                   argtmpvars }) in
      let callop = make_c_cmd_block (rangeconstraints @ [callop]) in
      let rcode =
        match lhs with
        | None -> []
        | Some lval ->
           let postconditions =
             resolve_postconditions args (self#get_postconditions fname) in
           let rvar = exp_translator#translate_lhs context lval in
           if rvar#isTmp then
             let memoryvars = env#get_memory_variables in
             let _ =
               log_diagnostics_result
                 ~tag:"abstract memory variables"
                 ~msg:env#get_functionname
                 __FILE__ __LINE__
                 (("callee: " ^ fname)
                  :: (List.map (fun v -> p2s v#toPretty) memoryvars)) in
             [make_c_cmd (ABSTRACT_VARS memoryvars)]
           else
             let ty = fenv#get_type_unrolled (env#get_variable_type rvar) in
             match ty with
             | TPtr _ when not (fname = "__errno_location") ->
                (* problem: rvar is not a registered memory variable, so env will
                   return all memory variables, which will all be abstracted,
                   causing loss of precision
                   Note: all errno interactions involve an assignment to a
                   pointer variable. To avoid having all memory variables
                   abstracted when errno is used, errno is excluded, as it
                   seems unlikely that the errno variable is aliased within
                   the function.
                 *)
                let optbasevar =
                  self#get_external_post_value postconditions fnargs in
                (* Memory variables are based on fixed values (initial
                   values, function return values), not on pointer
                   variables, so assigning rvar changes no memory location.
                   Abstracted are the memory variables based on the value
                   returned by this call (frVar): in a loop frVar also
                   denotes the value returned in an earlier iteration, and
                   memory variables based on it would be stale. (Before:
                   get_memory_variables_with_base rvar, which returns all
                   memory variables for a program variable rvar.) *)
                let based_on (v: variable_t) =
                  List.filter (fun mv ->
                      match (env#get_memory_reference mv)#get_base with
                      | CBaseVar (bv, _) ->
                         bv#getName#getSeqNumber = v#getName#getSeqNumber
                      | _ -> false) env#get_memory_variables in
                let memoryvars =
                  match optbasevar with
                  | Some (XVar v) -> env#get_memory_variables_with_base v
                  | _ -> based_on frVar in
                let _ =
                  log_diagnostics_result
                    ~tag:"abstract memory variables"
                    ~msg:env#get_functionname
                    __FILE__ __LINE__
                    (("callee: " ^ fname)
                     :: ("base: " ^ (p2s rvar#toPretty))
                     :: (List.map (fun v -> p2s v#toPretty) memoryvars)) in
                let fieldcode = make_c_cmd (ABSTRACT_VARS memoryvars) in
                let (rcode, rval) =
                  self#get_arg_post_value
                    postconditions fvid fnargs argvals frVar returntype in
                let assign = make_c_cmd (ASSIGN_NUM (rvar, rval)) in
                let postassert =
                  self#get_post_assert
                    postconditions fname fvid rvar fnargs argvals in
                [fieldcode; rcode; assign; postassert]
             | _ ->
                let (rcode,rval) =
                  self#get_arg_post_value
                    postconditions fvid fnargs argvals frVar returntype in
                let assign = make_c_cmd (ASSIGN_NUM (rvar, rval)) in
                let postassert =
                  self#get_post_assert
                    postconditions fname fvid rvar fnargs argvals in
                [rcode; assign; postassert] in
      let assertfail =
        if is_assert_fail_function fname then
          make_c_cmd (ASSERT FALSE)
        else
          make_c_nop () in
      let frameabstracts =
        make_c_cmd_block (frame_abstracts env (Some fname) context args) in
      let sideeffects = self#get_sideeffects fname fvid args fnxargs in
      let globalabstracts =
        make_c_cmd_block (global_abstracts env (Some fname) context args) in
      (* locations the callee preserves (preserves-value(( *arg n).f)): their
         value before the call is saved in a temporary and restored after the
         abstractions of the call; the postconditions (rcode) then refer to
         the restored value *)
      let preserved = self#get_preserved_variables fname fvid fnargs in
      let saves =
        List.map (fun (mv, tmp) ->
            make_c_cmd (ASSIGN_NUM (tmp, NUM_VAR mv))) preserved in
      let restores =
        List.map (fun (mv, tmp) ->
            make_c_cmd (make_assert (EQ (mv, tmp)))) preserved in
      let outparambounds =
        self#get_outparam_bound_code fname fvid args fnargs vinfo fnxargs frVar in
      Ok (argassigns
          @ saves
          @ [callop; assertfail; frameabstracts; sideeffects; globalabstracts]
          @ restores
          @ outparambounds
          @ rcode)

  (* Postconditions that bound a location addressed by an argument,
     ( *arg_n).f op t, with t a constant, an argument with a constant value,
     or a call term f(t1, .., tk) of a const function whose value for the
     constant arguments is given by a ground fact f(c1, .., ck) == v among
     the postconditions of the call (distributed with the case guarantees of
     f). Applied after the callee's effects. Without an error discriminator
     the bound is asserted on the location; with one it holds in the success
     outcome only: the location is assigned a call-post-value variable
     (CCHCallPostValue), and the bound is used by the checkers where the
     success condition is established for the return value of the call. At
     most one location per argument. *)
  method private get_outparam_bound_code
                   (fname: string)
                   (fvid: int)
                   (args: exp list)
                   (fnargs: xpr_t list)
                   (vinfo: varinfo)
                   (fnxargs: xpr_t option list)
                   (frVar: variable_t): c_cmd_t list =
    let (pcs, epcs) = resolve_postconditions args (self#get_postconditions fname) in
    let pcs = List.map fst pcs in
    let ground =
      List.filter_map (fun p ->
          match p with
          | XRelationalExpr (Eq, CallValue (f, targs), NumConstant v) ->
             let cs =
               List.filter_map (fun t ->
                   match t with NumConstant c -> Some c | _ -> None) targs in
             if List.length cs = List.length targs then Some (f, cs, v) else None
          | _ -> None) pcs in
    let rec bound_value (t: s_term_t): numerical_t option =
      match t with
      | NumConstant v -> Some v
      | ArgValue (ParFormal k, ArgNoOffset) ->
         (match List.nth_opt args (k - 1) with
          | Some e -> constant_arg_value e
          | None -> None)
      | CallValue (f, targs) ->
         let vs = List.map bound_value targs in
         if List.for_all Option.is_some vs then
           let vs = List.map Option.get vs in
           List.fold_left (fun acc (g, cs, v) ->
               match acc with
               | Some _ -> acc
               | None ->
                  if g = f
                     && List.length cs = List.length vs
                     && List.for_all2 (fun c w -> c#equal w) cs vs then
                    Some v
                  else
                    None) None ground
         else
           None
      | _ -> None in
    let bounds =
      List.fold_left (fun acc p ->
          match p with
          | XRelationalExpr
            ((Lt | Le | Eq | Gt | Ge) as op,
             ArgAddressedValue (ArgValue (ParFormal n, ArgNoOffset), soff),
             t2) when not (List.exists (fun (m, _, _, _, _) -> m = n) acc) ->
             (match (bound_value t2,
                     self#get_addressed_value_variable fvid n fnargs soff) with
              | (Some v, Some mv) -> acc @ [(n, op, v, mv, p)]
              | _ ->
                 begin
                   log_diagnostics_result
                     ~tag:"get_outparam_bound_code"
                     ~msg:env#get_functionname
                     __FILE__ __LINE__
                     ["callee: " ^ fname;
                      "not applied: "
                      ^ (p2s (CCHExternalPredicate.xpredicate_to_pretty p))];
                   acc
                 end)
          | _ -> acc) [] pcs in
    match bounds with
    | [] -> []
    | _ ->
       let tmpProvider = fun () -> env#mk_num_temp in
       let cstProvider = fun (n: numerical_t) -> env#mk_num_constant n in
       match CCHPostInitializedSymbol.success_condition (List.map fst epcs) with
       | None -> []
       | Some CCHPostInitializedSymbol.Always ->
          List.concat_map (fun (_, op, v, mv, _) ->
              let (code, bExp) =
                xpr2boolexpr tmpProvider cstProvider
                  (XOp (binop_to_xop op, [XVar mv; num_constant_expr v])) in
              [code; make_c_cmd (make_assert bExp)]) bounds
       | Some cond ->
          List.map (fun (n, op, v, mv, p) ->
              let pv =
                env#mk_function_sideeffect_value
                  location context vinfo fnxargs n (env#get_variable_type mv) in
              let cpv = {
                  CCHCallPostValue.cpv_callee = fname;
                  cpv_callee_vid = fvid;
                  cpv_line = location.line;
                  cpv_rv_index = frVar#getName#getSeqNumber;
                  cpv_condition = cond;
                  cpv_op = op;
                  cpv_bound = v;
                  cpv_post = p } in
              begin
                CCHCallPostValue.register
                  env#get_functionname pv#getName#getSeqNumber cpv;
                log_diagnostics_result
                  ~tag:"get_outparam_bound_code"
                  ~msg:env#get_functionname
                  __FILE__ __LINE__
                  [p2s mv#toPretty ^ " := " ^ (p2s pv#toPretty) ^ ": "
                   ^ (CCHCallPostValue.to_string cpv)];
                make_c_cmd (ASSIGN_NUM (mv, NUM_VAR pv))
              end) bounds

  (* memory variables of the locations that the callee preserves, according
     to the side-effect assumptions of the call site (preserves-value of a
     location addressed by an argument), each with a fresh temporary *)
  method private get_preserved_variables
                   (fname: string) (fvid: int) (args: xpr_t list) =
    List.fold_left (fun acc (se, _) ->
        match se with
        | XPreservesValue
          (ArgAddressedValue (ArgValue (ParFormal n, ArgNoOffset), soff)) ->
           (match self#get_addressed_value_variable fvid n args soff with
            | Some mv when not (List.exists (fun (v, _) -> v#equal mv) acc) ->
               let _ =
                 log_diagnostics_result
                   ~tag:"preserved value"
                   ~msg:env#get_functionname
                   __FILE__ __LINE__
                   ["callee: " ^ fname; p2s mv#toPretty] in
               (mv, env#mk_num_temp) :: acc
            | _ -> acc)
        | _ -> acc) []
      (get_sideeffects env#get_functionname (Some fname) context)

  method private set_indirect_call vinfo =
    if proof_scaffolding#has_indirect_callsite env#get_functionname context then
      let callsite =
        proof_scaffolding#get_indirect_callsite env#get_functionname context in
      callsite#set_callees [vinfo]
    else
      ch_error_log#add
        "indirect call not found"
        (LBLOCK [
             STR env#get_functionname;
             STR " @ ";
             INT location.line;
             STR ": ";
             STR vinfo.vname])

  method private translate_indirect_deref_call
                   (lhs: lval option)
                   (e: exp)
                   (args: exp list): nested_cmd_t list traceresult =
    let default =
      Ok ((make_c_cmd
             (OPERATION
                { op_name = new symbol_t ~atts:[p2s (exp_to_pretty e)] "indirect call";
                  op_args = [] }))
          :: (unknown_call_abstracts env exp_translator context lhs args)) in
    let xpr = exp_translator#translate_exp context e in
    match xpr with
    | XVar v when env#is_memory_address v ->
       let memref = env#get_memory_reference v in
       begin
         match memref#get_base with
         | CGlobalAddress v ->
            let (vinfo, _offset) = env#get_global_variable v in
            begin
              self#set_indirect_call vinfo;
              self#translate_known_call lhs vinfo.vname vinfo.vid args
            end
         | _ ->
            begin
              log_diagnostics_result
                ~tag:"translate_indirect_deref_call"
                ~msg:(env#get_functionname ^ "@" ^ (string_of_int location.line))
                __FILE__ __LINE__
                ["exp: " ^ (p2s (exp_to_pretty e))];
              default
            end
       end
    | _ ->
       begin
         log_diagnostics_result
           ~tag:"translate_indirect_deref_call"
           ~msg:(env#get_functionname ^ "@" ^ (string_of_int location.line))
           __FILE__ __LINE__
           ["exp: " ^ (p2s (exp_to_pretty e))];
         default
       end

  method private translate_indirect_call
                   (lhs: lval option)
                   (f: exp)
                   (args: exp list): nested_cmd_t list traceresult =
    begin
      log_diagnostics_result
        ~tag:"translate_indirect_call"
        ~msg:(env#get_functionname ^ "@" ^ (string_of_int location.line))
        __FILE__ __LINE__
        ["Indirect call: callee unknown; lhs, argument regions and globals "
         ^ "abstracted";
         "f: " ^ (p2s (exp_to_pretty f))];
      Ok (unknown_call_abstracts env exp_translator context lhs args)
    end

  method private get_external_post_value
                   (postconditions:
                      annotated_xpredicate_t list * annotated_xpredicate_t list)
                   (_args: xpr_t list): xpr_t option =
    let get_external_pc_value (acc: xpr_t option) ((pc, _): annotated_xpredicate_t) =
      match acc with
      | Some _ -> acc
      | _ ->
         match pc with
         | XExternalStateValue (ReturnValue, ExternalState name) ->
            let lhs = env#mk_external_state_variable name NUM_VAR_TYPE in
            orakel#get_external_state_value context lhs
         | _ -> acc in
    match postconditions with
    | ([], _) -> None
    | (pl, _) -> List.fold_left get_external_pc_value None pl

  (* [args] are the argument expressions translated before the call,
     [argvals] the temporaries holding their values at the call *)
  method private get_arg_post_value
                   (postconditions:
                      annotated_xpredicate_t list * annotated_xpredicate_t list)
                   (fvid: int)
                   (args: xpr_t list)
                   (argvals:xpr_t list)
                   (returnvalue:variable_t)
                   (returntype:typ) =
    let rval =
      match postconditions with
      | (l, [])
        | (l, [(XNull _, _)]) ->
         List.fold_left (fun acc (pc, _) ->
             match acc with
             | Some _ -> acc
             | _ ->
                match pc with
                | XRelationalExpr (Eq,ReturnValue,ArgValue(ParFormal n,ArgNoOffset))
                  | XRelationalExpr
                      (Eq,ArgValue(ParFormal n,ArgNoOffset),ReturnValue) ->
                   let tmpProvider = (fun () -> env#mk_num_temp) in
                   let cstProvider =
                     (fun (n: numerical_t) -> env#mk_num_constant n) in
                   let arg = List.nth argvals (n-1) in
                   Some (xpr2numexpr tmpProvider cstProvider arg)
                (* return == argn->f (e.g., an accessor of a field of a
                   struct passed by reference): the value of the call is the
                   value of the location; the function return value variable
                   is constrained as well, as it may stand for the value of
                   the call in the facts of other domains *)
                | XRelationalExpr
                    (Eq, ReturnValue,
                     ArgAddressedValue (ArgValue (ParFormal n, ArgNoOffset), soff)) ->
                   Option.map (fun mv ->
                       let cmd =
                         make_c_cmd
                           (make_assert
                              (EQ (returnvalue, mv))) in
                       (cmd, NUM_VAR mv))
                     (self#get_addressed_value_variable fvid n args soff)
                | XTainted (ReturnValue, lb, ub) ->
                   let xlb = match lb with
                     | Some (NumConstant n) -> Some (XConst (IntConst n))
                     | _ -> None in
                   let xub = match ub with
                     | Some (NumConstant n) -> Some (XConst (IntConst n))
                     | _ -> None in
                   let cmd = make_c_cmd SKIP in
                   let taintval =
                     env#mk_tainted_value returnvalue xlb xub returntype in
                   Some (cmd, NUM_VAR taintval)
                | _ -> None) None l
      | _ -> None in
    match rval with
    | Some (c, r) -> (c, r)
    | _ ->
       match returntype with
       | TPtr ((TInt _ | TFloat _ | TPtr _) as t, _) ->
          (* create a placeholder memory variable for the dereferenced return value *)
          let (rmemvar, rmemvarinit) =
            env#mk_base_address_memory_variable_init returnvalue NoOffset t NUM_VAR_TYPE in
          let cmd = make_c_cmd (ASSIGN_NUM (rmemvar, NUM_VAR rmemvarinit)) in
          (cmd, NUM_VAR returnvalue)
       | _ ->
          let _ =
            log_diagnostics_result
              ~tag:"get_arg_post_value"
              ~msg:env#get_functionname
              __FILE__ __LINE__
              ["returntype: " ^ (p2s (typ_to_pretty returntype))] in
          (make_c_cmd SKIP, NUM_VAR returnvalue)

  (* [get_addressed_value_variable fvid n args soff]: the variable for the
     location argn->soff in the post state, if argument n is a memory
     address (a fixed address, the same before and after the call) of an
     object whose type matches the pointed-to type of the callee's formal
     n; soff is a (possibly empty) chain of struct fields (union members
     overlap, C11 6.7.2.1p16, and are not included). *)
  method private get_addressed_value_variable
                   (fvid: int)
                   (n: int)
                   (args: xpr_t list)
                   (soff: s_offset_t): variable_t option =
    let unroll = fenv#get_type_unrolled in
    let same_shape t1 t2 =
      match (unroll t1, unroll t2) with
      | (TComp (k1, _), TComp (k2, _)) -> k1 = k2
      | (TInt (k1, _), TInt (k2, _)) -> k1 = k2
      | (TFloat (k1, _), TFloat (k2, _)) -> k1 = k2
      | (TEnum (e1, _), TEnum (e2, _)) -> e1 = e2
      | (TPtr _, TPtr _) -> true
      | _ -> false in
    let rec to_offset (t: typ) (soff: s_offset_t): offset option =
      match soff with
      | ArgNoOffset -> Some NoOffset
      | ArgFieldOffset (fname, rest) ->
         (match unroll t with
          | TComp (ckey, _) ->
             let cinfo = fenv#get_comp ckey in
             if cinfo.cstruct then
               match List.find_opt (fun f -> f.fname = fname) cinfo.cfields with
               | Some finfo ->
                  Option.map
                    (fun o -> Field ((fname, ckey), o)) (to_offset finfo.ftype rest)
               | None -> None
             else
               None
          | _ -> None)
      | ArgIndexOffset _ -> None in
    let formaltgt () =
      match fdecls#get_varinfo_by_vid fvid with
      | Ok vinfo ->
         (match unroll vinfo.vtype with
          | TFun (_, Some fargs, _, _) when n >= 1 && n <= List.length fargs ->
             let (_, ftype, _) = List.nth fargs (n-1) in
             (match unroll ftype with
              | TPtr (t, _) -> Some t
              | _ -> None)
          | _ -> None)
      | Error _ -> None in
    try
      match List.nth_opt args (n-1) with
      | Some (XVar v) when n >= 1 && env#is_memory_address v ->
         let (memref, moffset) = env#get_memory_address v in
         let objtype = type_of_offset fdecls memref#get_type moffset in
         (match formaltgt () with
          | Some tgt when same_shape objtype tgt ->
             Option.map (fun off ->
                 env#mk_memory_variable
                   memref#index (add_offset moffset off) NUM_VAR_TYPE)
               (to_offset objtype soff)
          | _ -> None)
      | _ -> None
    with
    | CCHFailure _ | Not_found | Invalid_argument _ | Failure _ -> None

  (* [args] are the argument expressions translated before the call,
     [argvals] the temporaries holding their values at the call *)
  method private get_post_assert
                   (postconditions:annotated_xpredicate_t list * annotated_xpredicate_t list)
                   (fname:string)
                   (_fvid:int)
                   (rvar:variable_t)
                   (args:xpr_t list)
                   (argvals:xpr_t list) =
    let tmpProvider = (fun () -> env#mk_num_temp) in
    let cstProvider = (fun (n:numerical_t) -> env#mk_num_constant n) in
    let get_assert x =
      let (code, bExp) = xpr2boolexpr tmpProvider cstProvider x in
      [code; make_c_cmd (make_assert bExp)] in
    let make_post_assert (pc, _) =
      match pc with
      | XNonNegative ReturnValue ->
         get_assert (XOp (XGe, [XVar rvar; int_constant_expr 0]))
      | XRelationalExpr (op,ReturnValue,NumConstant x) ->
         get_assert (XOp (binop_to_xop op, [XVar rvar; num_constant_expr x]))
      | XRelationalExpr (op, NumConstant x, ReturnValue) ->
         get_assert (XOp (binop_to_xop op, [num_constant_expr x; XVar rvar]))
      | XRelationalExpr (Eq,ReturnValue,ArgValue(ParFormal n,ArgNoOffset))
        | XRelationalExpr (Eq,ArgValue(ParFormal n,ArgNoOffset),ReturnValue) ->
         let arg = List.nth argvals (n-1) in
         let (code, x) = xpr2numexpr tmpProvider cstProvider arg in
         [code; make_c_cmd (ASSIGN_NUM (rvar, x))]
      | XRelationalExpr (op,ReturnValue,ArgValue(ParFormal n,ArgNoOffset)) ->
         let arg = List.nth argvals (n-1) in
         get_assert (XOp (binop_to_xop op, [XVar rvar; arg]))
      | XRelationalExpr (op,ArgValue(ParFormal n,ArgNoOffset),ReturnValue) ->
         let arg = List.nth argvals (n-1) in
         get_assert (XOp (binop_to_xop op, [arg; XVar rvar]))
      | XRelationalExpr (Lt, ReturnValue,
                         ByteSize(ArgValue(ParFormal n, ArgNoOffset))) ->
         let arg = List.nth args (n-1) in
         begin
           match arg with
           | XVar v when env#is_memory_address v ->
              let memref = env#get_memory_reference v in
              begin
                match memref#get_base with
                | CStackAddress stackvar when env#is_local_variable stackvar ->
                   let (vinfo, offset) = env#get_local_variable stackvar in
                   begin
                     match (vinfo.vtype,offset) with
                     | (TArray (_, Some len, _), NoOffset) ->
                        let b = exp_translator#translate_exp context len in
                        get_assert (XOp (XLt, [XVar rvar; b]))
                     | _ -> []
                   end
                | _ ->
                   begin
                     log_diagnostics_result
                       ~tag:"get_post_assert"
                       ~msg:env#get_functionname
                       __FILE__ __LINE__
                       ["Unused scalar postconditions";
                        fname ^ ": less-than-size : " ^ (x2s arg)];
                     []
                   end
              end
           | _ ->
              begin
                log_diagnostics_result
                  ~tag:"get_post_assert"
                  ~msg:env#get_functionname
                  __FILE__ __LINE__
                  ["Unused scalar postconditions";
                   fname ^ ": less-than-size : " ^ (x2s arg)];
                []
              end
         end
      | _ ->
         begin
           log_diagnostics_result
             ~tag:"get_post_assert"
             ~msg:env#get_functionname
             __FILE__ __LINE__
             ["Unused scalar postconditions";
              fname ^ ": " ^ (p2s (xpredicate_to_pretty pc))];
           []
         end in
    let make l = List.concat (List.map make_post_assert l) in
    match postconditions with
    | ([], []) -> make_c_nop ()
    | (pl, []) -> make_c_cmd_block (make pl)
    | (pl, el) -> make_c_branch [make pl; make el]

  method private get_postconditions
                   (fname:string):
                   (annotated_xpredicate_t list * annotated_xpredicate_t list) =
    get_postconditions env#get_functionname (Some fname) context

  method private get_sideeffects
                   (fname:string)
                   (fvid:int)
                   (fnargs:exp list)
                   (fnxargs: (xpr_t option) list) =
    let rec compose_offset base offset =
      match base with
      | NoOffset -> offset
      | Field (fuse, NoOffset) ->  Field (fuse,offset)
      | Field (fuse, foffset) -> Field (fuse, compose_offset foffset offset)
      | Index _ ->
         begin
           ch_error_log#add
             "compose offset"
             (LBLOCK [
                  STR "base: ";
                  offset_to_pretty base;
                  STR "; offset: ";
                  offset_to_pretty offset]);
           NoOffset
         end in
    let rec assign_se_struct arg baseoffset comp rhs =
      List.fold_left (fun acc f ->
          let foffset = Field ((f.fname,f.fckey), NoOffset)  in
          let offset = compose_offset baseoffset foffset in
          let lhs = exp_translator#translate_lhs context (Mem arg,offset) in
          let assign = make_c_cmd (ASSIGN_NUM (lhs, NUM_VAR rhs)) in
          let subassigns =
            match fenv#get_type_unrolled f.ftype with
            | TComp (ckey, _) ->
               let comp = fenv#get_comp ckey in
               assign_se_struct arg offset comp rhs
            | _ -> []  in
          (assign :: subassigns) @ acc) [] comp.cfields in

    match get_sideeffects env#get_functionname (Some fname) context with
    | [] ->
       make_c_cmd_block
         (arg_written_abstracts env exp_translator context fnargs)
    | l ->
       (* Without a library summary the side effects come from the callsite's
          side-effect assumptions and need not cover all arguments, so the
          objects addressed by the arguments are abstracted first, unless the
          callee modifies nothing (functional). *)
       let argabstracts =
         match get_function_summary fname with
         | Some _ -> []
         | None when List.exists (fun (p, _) -> p = XFunctional) l -> []
         | None -> arg_written_abstracts env exp_translator context fnargs in
       let assignments =
         List.fold_left (fun acc (se, _) ->
             match se with
             | XBlockWrite (ArgValue (ParFormal n, ArgNoOffset), _)
                  when Option.is_none (block_write_arg env fnargs n) -> acc
             | XBlockWrite (ArgValue (ParFormal n, ArgNoOffset), _) ->
                let arg = List.nth fnargs (n - 1) in
                let lhs =
                  exp_translator#translate_lhs context (Mem arg, NoOffset) in
                acc
                @ (arg_written_abstract env exp_translator context arg)
                @ (if lhs#isTmp then
                     let memoryvars = env#get_memory_variables in
                     let _ =
                       log_diagnostics_result
                         ~tag:"abstract memory variables"
                         ~msg:env#get_functionname
                         __FILE__ __LINE__
                         (List.map (fun v -> p2s v#toPretty) memoryvars) in
                     [CCMD (ABSTRACT_VARS memoryvars)]
                   else
                     let ty = fenv#get_type_unrolled (env#get_variable_type lhs) in
                     TR.tfold
                       ~ok:(fun vinfo ->
                         let sevar =
                           env#mk_function_sideeffect_value
                             location context vinfo fnxargs n ty in
                         let bwvar = env#mk_byte_sequence sevar None in
                         let assign = make_c_cmd  (ASSIGN_NUM (lhs, NUM_VAR bwvar)) in
                         let subassigns =
                           match ty with
                           | TComp (ckey,_) ->
                              let comp = fenv#get_comp ckey in
                              assign_se_struct arg NoOffset comp bwvar
                           | _ ->
                              [] in
                         assign :: subassigns)
                       ~error:(fun e ->
                         begin
                           log_error_result
                             ~tag:"get_sideeffects"
                             ~msg:env#get_functionname
                             __FILE__ __LINE__
                             ["Unable to retrieve varinfo from vid: " ^ (string_of_int fvid);
                              "Side effect assignment not included";
                              String.concat "; " e];
                           []
                         end)
                       (fdecls#get_varinfo_by_vid fvid))

             | XInitializesExternalState (ExternalState name,
                                          ArgValue (ParFormal n, ArgNoOffset)) ->
                let arg = List.nth fnargs (n - 1) in
                let assigns =
                  match arg with
                  | CastE (_, Const (CInt (i64, _, _)))
                       when (Int64.compare i64 Int64.zero) = 0 -> []
                  | _ ->
                     let xarg = exp_translator#translate_exp context arg in
                     let lhs = env#mk_external_state_variable name NUM_VAR_TYPE in
                     match xarg with
                     | XVar v -> [make_c_cmd (ASSIGN_NUM (lhs, NUM_VAR v))]
                     | _ -> [] in
                assigns @ acc

             | XFormattedInput (ArgValue (ParFormal n,ArgNoOffset)) ->
                let (assignments,_) =
                  List.fold_left (fun (acc, i) arg ->
                      let taintedvar_r =
                        self#get_formatted_input_taintedvar fvid i arg fnxargs in
                      match arg with
                      | AddrOf lval | StartOf lval ->
                         let v = exp_translator#translate_lhs context lval in
                         TR.tfold
                           ~ok:(fun taintedvar ->
                             let assign = ASSIGN_NUM (v, NUM_VAR taintedvar) in
                             ((make_c_cmd assign) :: acc, i + 1))
                           ~error:(fun e ->
                             let abstractvar = ABSTRACT_VARS [v] in
                             begin
                               log_error_result
                                 ~tag:"get_sideeffects:formatted_input"
                                 ~msg:env#get_functionname
                                 __FILE__ __LINE__
                                 ["Unable to create sideeffects value for vinfo "
                                  ^ "with fvid " ^ (string_of_int fvid);
                                  "No value to assign to the sideeffect variable "
                                  ^ (p2s v#toPretty);
                                  "Abstracting " ^ (p2s v#toPretty) ^ " instead";
                                  String.concat "; " e];
                               ((make_c_cmd abstractvar) :: acc, i + 1)
                             end)
                         taintedvar_r
                      | _ ->
                         let v = exp_translator#translate_exp context arg in
                         match v with
                         | XVar v ->
                            if env#is_memory_address v then
                              let memaddress = env#get_memory_reference v in
                              if memaddress#is_stack_reference then
                                let stackvar = memaddress#get_stack_address_var in
                                TR.tfold
                                ~ok:(fun taintedvar ->
                                  let assign =
                                    ASSIGN_NUM (stackvar, NUM_VAR taintedvar) in
                                  ((make_c_cmd assign) :: acc, i + 1))
                                ~error:(fun e ->
                                  let abstractvar = ABSTRACT_VARS [v] in
                                  begin
                                    log_error_result
                                      ~tag:"get_sideeffects:formatted input"
                                      ~msg:env#get_functionname
                                      __FILE__ __LINE__
                                      ["Unable to create sideeffects value for vinfo "
                                       ^ "with fvid " ^ (string_of_int fvid);
                                       "No value to assign to the sideeffect stack "
                                       ^ "variable " ^ (p2s v#toPretty);
                                       "Abstracting " ^ (p2s v#toPretty) ^ " instead";
                                       String.concat "; " e];
                                    ((make_c_cmd abstractvar) :: acc, i + 1)
                                  end)
                                taintedvar_r
                              else if memaddress#is_global_reference then
                                let globalvar = memaddress#get_global_address_var in
                                TR.tfold
                                  ~ok:(fun taintedvar ->
                                    let assign =
                                      ASSIGN_NUM (globalvar, NUM_VAR taintedvar) in
                                    ((make_c_cmd assign) :: acc, i + 1))
                                  ~error:(fun e ->
                                    let abstractvar = ABSTRACT_VARS [v] in
                                    begin
                                      log_error_result
                                        ~tag:"get_sideeffects:formatted input"
                                        ~msg:env#get_functionname
                                        __FILE__ __LINE__
                                        ["Unable to create sideeffects value for vinfo "
                                         ^ "with fvid " ^ (string_of_int fvid);
                                         "No value to assign to the sideeffect global "
                                         ^ "variable " ^ (p2s v#toPretty);
                                         "Abstracting " ^ ( p2s v#toPretty) ^ " instead";
                                         String.concat "; " e];
                                      ((make_c_cmd abstractvar) :: acc, i + 1)
                                    end)
                                  taintedvar_r
                              else
                                (acc, i + 1)
                            else
                              (acc, i+1)
                         | _ -> (acc, i + 1)) ([], n) fnargs in
                assignments @ acc
             | _ -> acc) [] l in
       make_c_cmd_block (argabstracts @ assignments)

  method private get_formatted_input_taintedvar
                   (fvid: int)
                   (argindex: int)
                   (arg: exp)
                   (fnxargs: (xpr_t option) list): variable_t traceresult =
    let* vinfo = fdecls#get_varinfo_by_vid fvid in
    let* argty = type_of_exp fdecls arg in
    let* ty =
      match fenv#get_type_unrolled argty with
      | TPtr (t, _) -> Ok t
      | t ->
         Error [
             (elocm __LINE__) ^ "get_formatted_input_taintedvar";
             "Unexpected type for argument " ^ (string_of_int argindex)
             ^ ": " ^ (p2s (typ_to_pretty t))] in
    let sevar =
      env#mk_function_sideeffect_value
        location context vinfo fnxargs argindex ty in
    let (xoptlb, xoptub) =
      match ty with
      | TInt (ik, []) ->
         (Some (num_constant_expr (get_safe_lowerbound ik)),
          Some (num_constant_expr (get_safe_upperbound ik)))
      | _ -> (None, None) in
    Ok (env#mk_tainted_value sevar xoptlb xoptub ty)

end


class valueset_call_translator_t
        (env:c_environment_int)
        (orakel:orakel_int)
        (exp_translator:exp_translator_int):call_translator_int =
object (self)

  val mutable context = mk_program_context ()
  val fdecls = env#get_fdecls
  val mutable location = unknown_location

  method translate
           (ctxt: program_context_int)
           (loc: location)
           (lhs: lval option)
           (f: exp)
           (args:exp list): c_cmd_t list traceresult =
    let _ = context <- ctxt in
    let _ = location <- loc in
    match f with
    | Lval (Var (fname, fvid), NoOffset) ->     (* direct call *)
       if call_does_not_return env#get_functionname (Some fname) context then
         let _ =
           chlog#add
             "call does not return (valuesets)"
             (LBLOCK [STR env#get_functionname; STR ": "; STR fname]) in
         Ok [make_c_cmd (ASSERT FALSE)]
       else
         let* vinfo = fdecls#get_varinfo_by_vid fvid in
         let fnargs = List.map (exp_translator#translate_exp ctxt) args in
         let fnxargs = List.map (orakel#get_external_value ctxt) fnargs in
         let callop =
           make_c_cmd
             (OPERATION
                { op_name = new symbol_t ~atts:[fname] "call";
                  op_args = [] }) in
         let* returntype =
           match fenv#get_type_unrolled vinfo.vtype with
           | TFun (ty, _, _, _) -> Ok ty
           | _ ->
              Error [(elocm __LINE__) ^ "valueset_translator: translate";
                     "Unexpected type for function variable: " ^ fname
                     ^ ": " ^ (p2s (typ_to_pretty vinfo.vtype))] in
         let rcode =
           match lhs with
           | None -> []
           | Some lval ->
              let postconditions =
                resolve_postconditions args (self#get_postconditions fname) in
              let frVar =
                env#mk_function_return_value loc context vinfo fnxargs in
              let rvar = exp_translator#translate_lhs ctxt lval in
              if rvar#isTmp then
                let memoryvars = env#get_memory_variables in
                let _ =
                  log_diagnostics_result
                    ~tag:"abstract memory variables"
                    ~msg:env#get_functionname
                    __FILE__ __LINE__
                    (List.map (fun v -> p2s v#toPretty) memoryvars) in
                [make_c_cmd (ABSTRACT_VARS memoryvars)]
              else
                let ty = fenv#get_type_unrolled (env#get_variable_type rvar) in
                match ty with
                | TComp _ ->
                   let memoryvars = env#get_memory_variables_with_base rvar in
                   let _ =
                     log_diagnostics_result
                       ~tag:"abstract memory variables"
                       ~msg:env#get_functionname
                       __FILE__ __LINE__
                       (List.map (fun v -> p2s v#toPretty) memoryvars) in
                   [make_c_cmd (ABSTRACT_VARS memoryvars)]
                | _  ->
                   let (rcode, rval) =
                     self#get_arg_post_value
                       postconditions fnargs frVar returntype in
                   let assign = make_c_cmd (ASSIGN_NUM (rvar, rval)) in
                   let postassert =
                     self#get_post_assert
                       postconditions fname fvid rvar fnargs in
                   let domainop =
                     match type_of_lval fdecls lval with
                     | Ok (TPtr (_t,_)) ->
                        (* let frVar = env#mk_base_address_value frVar NoOffset t in *)
                        make_c_cmd
                          (DOMAIN_OPERATION (
                               [valueset_domain],
                               { op_name = new symbol_t "initialize_with_null";
                                 op_args = [(frVar#getName#getBaseName,
                                             frVar,
                                             READ)]}))
                     | _ -> make_c_nop () in
                   [rcode;  domainop; assign; postassert] in
         let frameabstracts =
           make_c_cmd_block (frame_abstracts env (Some fname) ctxt args) in
         let sideeffects = self#get_sideeffects fname fvid args fnxargs in
         let globalabstracts =
           make_c_cmd_block (global_abstracts env (Some fname) ctxt args) in
         Ok ([callop] @ [frameabstracts; sideeffects; globalabstracts] @ rcode)
    | _ ->
       let callop =
         make_c_cmd
           (OPERATION
              { op_name = new symbol_t ~atts:[p2s (exp_to_pretty f)]
                            "indirect call";
                op_args = [] }) in
       Ok (callop :: (unknown_call_abstracts env exp_translator ctxt lhs args))

  method private get_arg_post_value
                   (postconditions:
                      annotated_xpredicate_t list * annotated_xpredicate_t list)
                   (args:xpr_t list)
                   (returnvalue:variable_t)
                   (returntype:typ) =
    let rval =
      match postconditions with
      | (l, []) ->
         List.fold_left (fun acc (pc, _) ->
             match acc with
             | Some _ -> acc
             | _ ->
                match pc with
                | XRelationalExpr
                  (Eq, ReturnValue, ArgValue(ParFormal n,ArgNoOffset))
                  | XRelationalExpr
                      (Eq, ArgValue(ParFormal n, ArgNoOffset), ReturnValue) ->
                   let tmpProvider = (fun () -> env#mk_num_temp) in
                   let cstProvider =
                     (fun (n:numerical_t) -> env#mk_num_constant n) in
                   let arg = List.nth args (n-1) in
                   Some (xpr2numexpr tmpProvider cstProvider arg)
                | XTainted (ReturnValue, lb, ub) ->
                   let xlb = match lb with
                     | Some (NumConstant n) -> Some (XConst (IntConst n))
                     | _ -> None in
                   let xub = match ub with
                     | Some (NumConstant n) -> Some (XConst (IntConst n))
                     | _ -> None in
                   let cmd = make_c_cmd SKIP in
                   let taintval =
                     env#mk_tainted_value returnvalue xlb xub returntype in
                   Some (cmd, NUM_VAR taintval)
                | _ -> None) None l
      | _ -> None in
    match rval with
    | Some (c, r) -> (c, r)
    | _ ->
       match returntype with
       | TPtr ((TInt _ | TFloat _ | TPtr _) as t, _) ->
          (* create a placeholder memory variable for the dereferenced return value *)
          let (rmemvar, rmemvarinit) =
            env#mk_base_address_memory_variable_init
              returnvalue NoOffset t NUM_VAR_TYPE in
          let cmd = make_c_cmd (ASSIGN_NUM (rmemvar, NUM_VAR rmemvarinit)) in
          (cmd, NUM_VAR returnvalue)
       | _ ->
          let _ =
            log_diagnostics_result
              ~tag:"get_arg_post_value"
              ~msg:env#get_functionname
              __FILE__ __LINE__
              ["returntype: " ^ (p2s (typ_to_pretty returntype))] in
          (make_c_cmd SKIP, NUM_VAR returnvalue)

  method private get_post_assert
                   (postconditions:
                      annotated_xpredicate_t list * annotated_xpredicate_t list)
                   (fname:string)
                   (_fvid:int)
                   (rvar:variable_t)
                   (args:xpr_t list) =
    let tmpProvider = (fun () -> env#mk_num_temp) in
    let cstProvider = (fun (n:numerical_t) -> env#mk_num_constant n) in
    let get_assert x =
      let (code, bExp) = xpr2boolexpr tmpProvider cstProvider x in
      [code; make_c_cmd (make_assert bExp)] in
    let make_post_assert (pc,_) =
      match pc with
      | XNonNegative ReturnValue ->
         get_assert (XOp (XGe, [XVar rvar; int_constant_expr 0]))
      | XRelationalExpr (op,ReturnValue,NumConstant x) ->
         get_assert (XOp (binop_to_xop op, [XVar rvar; num_constant_expr x]))
      | XRelationalExpr (op, NumConstant x, ReturnValue) ->
         get_assert (XOp (binop_to_xop op, [num_constant_expr x; XVar rvar]))
      | XRelationalExpr (Eq,ReturnValue,ArgValue(ParFormal n,ArgNoOffset))
        | XRelationalExpr (Eq,ArgValue(ParFormal n,ArgNoOffset),ReturnValue) ->
         let arg = List.nth args (n-1) in
         let (code,x) = xpr2numexpr tmpProvider cstProvider arg in
         [code; make_c_cmd (ASSIGN_NUM (rvar, x))]
      | XRelationalExpr (op,ReturnValue,ArgValue(ParFormal n,ArgNoOffset)) ->
         let arg = List.nth args (n-1) in
         get_assert (XOp (binop_to_xop op, [XVar rvar; arg]))
      | XRelationalExpr (op,ArgValue(ParFormal n,ArgNoOffset),ReturnValue) ->
         let arg = List.nth args (n-1) in
         get_assert (XOp (binop_to_xop op, [arg; XVar rvar]))
      | XRelationalExpr (Lt,
                         ReturnValue,
                         ByteSize(ArgValue(ParFormal n,ArgNoOffset))) ->
         let arg = List.nth args (n-1) in
         begin
           match arg with
           | XVar v when env#is_memory_address v ->
              let memref = env#get_memory_reference v in
              begin
                match memref#get_base with
                | CStackAddress stackvar when env#is_local_variable stackvar ->
                   let (vinfo,offset) = env#get_local_variable stackvar in
                   begin
                     match (vinfo.vtype, offset) with
                     | (TArray (_, Some len, _), NoOffset) ->
                        let b = exp_translator#translate_exp context len in
                        get_assert (XOp (XLt, [XVar rvar; b]))
                     | _ -> []
                   end
                | _ ->
                   begin
                     log_diagnostics_result
                       ~tag:"get_post_assert"
                       ~msg:env#get_functionname
                       __FILE__ __LINE__
                       ["Unused scalar postconditions";
                        fname ^ ": less-than-size : " ^ (x2s arg)];
                     []
                   end
              end
           | _ ->
              begin
                log_diagnostics_result
                  ~tag:"get_post_assert"
                  ~msg:env#get_functionname
                  __FILE__ __LINE__
                  ["Unused scalar postconditions";
                   fname ^ ": less-than-size : " ^ (x2s arg)];
                []
              end
         end
      | _ ->
         begin
           log_diagnostics_result
             ~tag:"get_post_assert"
             ~msg:env#get_functionname
             __FILE__ __LINE__
             ["Unused scalar postconditions";
              fname ^ ": " ^ (p2s (xpredicate_to_pretty pc))];
           []
         end in
    let make l = List.concat (List.map make_post_assert l) in
    match postconditions with
    | ([], []) -> make_c_nop ()
    | (pl, []) -> make_c_cmd_block (make pl)
    | (pl, el) -> make_c_branch [make pl; make el]

  method private get_postconditions (fname:string) =
    get_postconditions env#get_functionname (Some fname) context

  method private get_sideeffects
                   (fname:string)
                   (fvid:int)
                   (fnargs:exp list)
                   (fnxargs: (xpr_t option) list) =
    let rec compose_offset base offset =
      match base with
      | NoOffset -> offset
      | Field (fuse, NoOffset) -> Field (fuse,offset)
      | Field (fuse, foffset) -> Field (fuse, compose_offset foffset offset)
      | Index _ ->
         begin
           ch_error_log#add
             "compose offset"
             (LBLOCK [
                  STR "base: ";
                  offset_to_pretty base;
                  STR "; offset: ";
                  offset_to_pretty offset]);
           NoOffset
         end in
    let rec assign_se_struct arg baseoffset comp rhs =
      List.fold_left (fun acc f ->
          let foffset = Field ((f.fname, f. fckey), NoOffset)  in
          let offset = compose_offset baseoffset foffset in
          let lhs = exp_translator#translate_lhs context (Mem arg, offset) in
          let assign = make_c_cmd  (ASSIGN_NUM (lhs, NUM_VAR rhs)) in
          let subassigns =
            match fenv#get_type_unrolled f.ftype with
            | TComp (ckey, _) ->
               let comp = fenv#get_comp ckey in
               assign_se_struct arg offset comp rhs
            | _ -> []  in
          (assign :: subassigns) @ acc) [] comp.cfields in

    match get_sideeffects env#get_functionname (Some fname) context with
    | [] ->
       make_c_cmd_block
         (arg_written_abstracts env exp_translator context fnargs)
    | l ->
       (* Without a library summary the side effects come from the callsite's
          side-effect assumptions and need not cover all arguments, so the
          objects addressed by the arguments are abstracted first (issue 36),
          unless the callee modifies nothing (functional). *)
       let argabstracts =
         match get_function_summary fname with
         | Some _ -> []
         | None when List.exists (fun (p, _) -> p = XFunctional) l -> []
         | None -> arg_written_abstracts env exp_translator context fnargs in
       let assignments =
         List.fold_left (fun acc (se, _) ->
             match se with
             | XBlockWrite (ArgValue (ParFormal n, ArgNoOffset), _)
                  when Option.is_none (block_write_arg env fnargs n) -> acc
             | XBlockWrite (ArgValue (ParFormal n,ArgNoOffset), _) ->
                let arg = List.nth fnargs (n - 1) in
                let lhs =
                  exp_translator#translate_lhs context (Mem arg,NoOffset) in
                acc
                @ (arg_written_abstract env exp_translator context arg)
                @ (if lhs#isTmp then
                     let memoryvars = env#get_memory_variables in
                     let _ =
                       log_diagnostics_result
                         ~tag:"abstract memory variables"
                         ~msg:env#get_functionname
                         __FILE__ __LINE__
                         (List.map (fun v -> p2s v#toPretty) memoryvars) in
                     [CCMD (ABSTRACT_VARS memoryvars)]
                   else
                     let ty = fenv#get_type_unrolled (env#get_variable_type lhs) in
                     TR.tfold
                       ~ok:(fun vinfo ->
                         let sevar =
                           env#mk_function_sideeffect_value
                             location context vinfo fnxargs n ty in
                         let bwvar = env#mk_byte_sequence sevar None in
                         let assign = make_c_cmd  (ASSIGN_NUM (lhs, NUM_VAR bwvar)) in
                         let subassigns =
                           match ty with
                           | TComp (ckey, _) ->
                              let comp = fenv#get_comp ckey in
                              assign_se_struct arg NoOffset comp bwvar
                           | _ ->
                              [] in
                         assign :: subassigns)
                       ~error:(fun e ->
                         begin
                           log_error_result
                             ~tag:"get_sideeffects"
                             ~msg:env#get_functionname
                             __FILE__ __LINE__
                             ["Unable to retrieve varinfo from vid: " ^ (string_of_int fvid);
                              "Side effect assignment not included";
                              String.concat "; " e];
                           []
                         end)
                       (fdecls#get_varinfo_by_vid fvid))

             | XFormattedInput (ArgValue (ParFormal n, ArgNoOffset)) ->
                let (assignments, _) =
                  List.fold_left (fun (acc, i) arg ->
                      let taintedvar_r =
                        self#get_vs_formatted_input_taintedvar fvid i arg fnxargs in
                      match arg with
                      | AddrOf lval | StartOf lval ->
                         let v = exp_translator#translate_lhs context lval in
                         TR.tfold
                           ~ok:(fun taintedvar ->
                             let assign = ASSIGN_NUM (v, NUM_VAR taintedvar) in
                             ((make_c_cmd assign) :: acc,i + 1))
                           ~error:(fun e ->
                             let abstractvar = ABSTRACT_VARS [v] in
                             begin
                               log_error_result
                                 ~tag:"get_sideeffects:formatted_input"
                                 ~msg:env#get_functionname
                                 __FILE__ __LINE__
                                 ["Unable to create sideeffects value for vinfo "
                                  ^ "with fvid " ^ (string_of_int fvid);
                                  "No value to assign to the sideeffect variable "
                                  ^ (p2s v#toPretty);
                                  "Abstracting " ^ (p2s v#toPretty) ^ " instead";
                                  String.concat "; " e];
                               ((make_c_cmd abstractvar) :: acc, i + 1)
                             end)
                         taintedvar_r
                      | _ ->
                         let v = exp_translator#translate_exp context arg in
                         match v with
                         | XVar v ->
                            if env#is_memory_address v then
                              let memaddress = env#get_memory_reference v in
                              if memaddress#is_stack_reference then
                                let stackvar = memaddress#get_stack_address_var in
                                TR.tfold
                                ~ok:(fun taintedvar ->
                                  let assign =
                                    ASSIGN_NUM (stackvar, NUM_VAR taintedvar) in
                                  ((make_c_cmd assign) :: acc, i + 1))
                                ~error:(fun e ->
                                  let abstractvar = ABSTRACT_VARS [v] in
                                  begin
                                    log_error_result
                                      ~tag:"get_sideeffects:formatted input"
                                      ~msg:env#get_functionname
                                      __FILE__ __LINE__
                                      ["Unable to create sideeffects value for vinfo "
                                       ^ "with fvid " ^ (string_of_int fvid);
                                       "No value to assign to the sideeffect stack "
                                       ^ "variable " ^ (p2s v#toPretty);
                                       "Abstracting " ^ (p2s v#toPretty) ^ " instead";
                                       String.concat "; " e];
                                    ((make_c_cmd abstractvar) :: acc, i + 1)
                                  end)
                                taintedvar_r
                              else if memaddress#is_global_reference then
                                let globalvar = memaddress#get_global_address_var in
                                TR.tfold
                                  ~ok:(fun taintedvar ->
                                    let assign =
                                      ASSIGN_NUM (globalvar, NUM_VAR taintedvar) in
                                    ((make_c_cmd assign) :: acc, i + 1))
                                  ~error:(fun e ->
                                    let abstractvar = ABSTRACT_VARS [v] in
                                    begin
                                      log_error_result
                                        ~tag:"get_sideeffects:formatted input"
                                        ~msg:env#get_functionname
                                        __FILE__ __LINE__
                                        ["Unable to create sideeffects value for vinfo "
                                         ^ "with fvid " ^ (string_of_int fvid);
                                         "No value to assign to the sideeffect global "
                                         ^ "variable " ^ (p2s v#toPretty);
                                         "Abstracting " ^ ( p2s v#toPretty) ^ " instead";
                                         String.concat "; " e];
                                      ((make_c_cmd abstractvar) :: acc, i + 1)
                                    end)
                                  taintedvar_r
                                  (*
                         match v with
                         | XVar v ->
                            if env#is_memory_address v then
                              let memaddress = env#get_memory_reference v in
                              if memaddress#is_stack_reference then
                                let stackvar = memaddress#get_stack_address_var in
                                let assign =
                                  ASSIGN_NUM (stackvar, NUM_VAR taintedvar) in
                                ((make_c_cmd assign) :: acc, i+1)
                              else if memaddress#is_global_reference then
                                let globalvar =
                                  memaddress#get_global_address_var in
                                let assign =
                                  ASSIGN_NUM (globalvar, NUM_VAR taintedvar) in
                                ((make_c_cmd assign) :: acc, i+1)
                                   *)
                              else
                                (acc, i+1)
                            else
                              (acc, i+1)
                         | _ -> (acc, i+1)) ([], n) fnargs in
                assignments @ acc
             | _ -> acc) [] l in
       make_c_cmd_block (argabstracts @ assignments)

  method private get_vs_formatted_input_taintedvar
                   (fvid: int)
                   (argindex: int)
                   (arg: exp)
                   (fnxargs: (xpr_t option) list): variable_t traceresult =
    let* vinfo = fdecls#get_varinfo_by_vid fvid in
    let* argty = type_of_exp fdecls arg in
    let* ty =
      match fenv#get_type_unrolled argty with
      | TPtr (t, _) -> Ok t
      | t ->
         Error [
             (elocm __LINE__) ^ "get_formatted_input_taintedvar";
             "Unexpected type for argument " ^ (string_of_int argindex)
             ^ ": " ^ (p2s (typ_to_pretty t))] in
    let sevar =
      env#mk_function_sideeffect_value
        location context vinfo fnxargs argindex ty in
    let (xoptlb, xoptub) =
      match ty with
      | TInt (ik, []) ->
         (Some (num_constant_expr (get_safe_lowerbound ik)),
          Some (num_constant_expr (get_safe_upperbound ik)))
      | _ -> (None, None) in
    Ok (env#mk_tainted_value sevar xoptlb xoptub ty)

end


(* --------------------------------------------------------------------------
   The symbolic call translator creates semantics for three conditions:
   - initialization of variables

   1. Initialization

   Variables can be set to initialized by the call translator in two ways:
   a) by assignment to the return value: x = f(..), in which case x is
      assigned the symbol assignedAt@<line>, similar to regular assignment
   b) by side effect to a passed pointer variable: f(x), in which case
      *x is assigned the symbol assignedAt@<line>@by<f>.
      Assignment by side effect is derived from the function summary of f
   -------------------------------------------------------------------------- *)

class sym_call_translator_t
        (env:c_environment_int)
        (orakel:orakel_int)
        (exp_translator:exp_translator_int):call_translator_int =
object (self)

  val mutable context = mk_program_context ()
  val fdecls = env#get_fdecls
  val mutable location = unknown_location

  method translate
           (ctxt:program_context_int)
           (loc:location)
           (lhs:lval option)
           (f:exp)
           (args:exp list):nested_cmd_t list traceresult =
    let _ = context <- ctxt in
    let _ = location <- loc in
    match f with
    | Lval (Var (fname,fvid), NoOffset) ->                (* direct call *)
       let fnargs = List.map (exp_translator#translate_exp ctxt) args in
       let postconditions = self#get_postconditions fname args fnargs in
       let callop =
         make_c_cmd
           (OPERATION
              { op_name = new symbol_t ~atts:[fname] "call";
                op_args = [] }) in
       let rvar, rcode =
         match lhs with
         | None -> None, []
         | Some lval ->
            let rvar = exp_translator#translate_lhs context lval in
            if rvar#isTmp then
              let memoryvars = env#get_memory_variables in
              let _ =
                log_diagnostics_result
                  ~tag:"abstract memory variables"
                  ~msg:env#get_functionname
                  __FILE__ __LINE__
                  (List.map (fun v -> p2s v#toPretty) memoryvars) in
              Some rvar, [make_c_cmd (ABSTRACT_VARS memoryvars)]
            else
              let ty = fenv#get_type_unrolled (env#get_variable_type rvar)  in
              match ty with
              | TComp _ ->
                 let memoryvars = env#get_memory_variables_with_base rvar in
                 let _ =
                   log_diagnostics_result
                     ~tag:"abstract memory variables"
                     ~msg:env#get_functionname
                     __FILE__ __LINE__
                     (List.map (fun v -> p2s v#toPretty) memoryvars) in
                 Some rvar, [make_c_cmd (ABSTRACT_VARS memoryvars)]
              | _ ->
                  let atts = ["rv:"; fname] in
                  let sym =
                    new symbol_t ~atts ("assignedAt#" ^ (string_of_int loc.line)) in
                  Some rvar, [make_c_cmd (ASSIGN_SYM (rvar, SYM sym))] in
       let sideeffect = self#get_sideeffect fname fvid args fnargs rvar in
       let outparams = self#get_outparam_post_assigns fname fvid args fnargs in
       Ok (callop :: (sideeffect @ postconditions @ rcode @ outparams))

    | _ ->                                             (* indirect call *)
       let callop =
         make_c_cmd
           (OPERATION
              { op_name =
                  new symbol_t ~atts:[p2s (exp_to_pretty f)] "indirect call";
                op_args = [] }) in
       let rcode =
         match lhs with
         | None -> []
         | Some lval ->
            let rvar = exp_translator#translate_lhs context lval in
            let atts = ["indirect-call-rv:"; p2s (exp_to_pretty f)] in
            let sym =
              new symbol_t ~atts ("assignedAt#" ^ (string_of_int loc.line)) in
            [make_c_cmd (ASSIGN_SYM (rvar, SYM sym))] in
       Ok (callop :: (self#havoc_errno_write @ rcode))

  (* The value of a length argument that is an integer constant expression:
     integer constants, sizeof (type or expression; via
     CCHCheckValid.get_num_value), casts, and +, -, *. A value is accepted
     only if it is representable in the type of every cast and operation, so
     that it is the value of the expression in C (no conversion or
     wrap-around, C11 6.3.1.3); otherwise None (no initialized-range fact).
     Analyzer issue #88(c). *)
  method private constant_length_value (e: exp): numerical_t option =
    let fits (n: numerical_t) (t: typ) =
      match fenv#get_type_unrolled t with
      | TInt (ik, _) -> CCHTypesUtil.int_fits_kind n ik
      | _ -> false in
    let rec eval (x: exp): numerical_t option =
      match x with
      | Const (CInt (i64, ik, _)) ->
         Some (mkNumerical_big (CCHBasicUtil.cint_to_big i64 ik))
      | CastE (t, y) ->
         (match eval y with Some n when fits n t -> Some n | _ -> None)
      | SizeOf _ | SizeOfE _ -> CCHCheckValid.get_num_value env#get_fdecls x
      | BinOp ((PlusA | MinusA | Mult) as op, x1, x2, t) ->
         (match (eval x1, eval x2) with
          | (Some n1, Some n2) ->
             let r =
               match op with
               | PlusA -> n1#add n2
               | MinusA -> n1#sub n2
               | _ -> n1#mult n2 in
             if fits r t then Some r else None
          | _ -> None)
      | _ -> None in
    eval e

  method private get_postconditions
                   (fname:string) (args:exp list) (_fnargs:xpr_t list) =
    let (pcs, epcs) =
      get_postconditions env#get_functionname (Some fname) context in
    (* conditional postconditions apply only if their guard holds for the
       arguments of this call *)
    let pcs =
      List.filter_map (fun (pc, a) ->
          match CCHExternalPredicate.resolve_xconditionals
                  ~intvalue:constant_arg_value args [pc] with
          | [p] -> Some (p, a)
          | _ -> None) pcs in
    let _ =
      log_diagnostics_result
        ~tag:"sym:get_postconditions"
        ~msg:env#get_functionname
        __FILE__ __LINE__
        ["pcs: " ^
           (String.concat ", " (List.map annotated_xpredicate_to_string pcs))] in
    (* The initialized-range symbol carries no condition, so the
       postcondition is applied only if it holds in every outcome (no error
       discriminator), e.g., memcpy, memset; not for asctime_r, read. *)
    let unconditional =
      match CCHPostInitializedSymbol.success_condition (List.map fst epcs) with
      | Some CCHPostInitializedSymbol.Always -> true
      | _ -> false in
    List.concat
      (List.map (fun (pc, _) ->
           match pc with
           | XInitializedRange _ when not unconditional ->
              begin
                log_diagnostics_result
                  ~tag:"sym:get_postconditions"
                  ~msg:env#get_functionname
                  __FILE__ __LINE__
                  ["initialized-range postcondition of " ^ fname
                   ^ " holds in the success outcome only: not applied"];
                []
              end
           | XInitializedRange (base, len) ->
              let basevar =
                match base with
                | ArgValue (ParFormal n, ArgNoOffset) ->
                   let arg = List.nth args (n-1) in
                   begin
                     match arg with
                     |CastE (_, StartOf (Var (_vname, vid), offset))
                      | CastE (_, AddrOf (Var (_vname, vid), offset)) ->
                       TR.tfold
                         ~ok:(fun vinfo ->
                           Some (env#mk_program_var vinfo offset SYM_VAR_TYPE))
                         ~error:(fun err ->
                           begin
                             log_diagnostics_result
                               ~tag:"get_postconditions"
                               ~msg:env#get_functionname
                               __FILE__ __LINE__
                               [String.concat ", " err];
                             None
                           end)
                         (env#get_varinfo vid)
                     | CastE (_, Lval (Var (_vname, vid), offset)) ->
                        TR.tfold
                          ~ok:(fun vinfo ->
                            Some (env#mk_program_var vinfo offset SYM_VAR_TYPE))
                          ~error:(fun err ->
                            begin
                              log_diagnostics_result
                                ~tag:"get_postconditions"
                                ~msg:env#get_functionname
                                __FILE__ __LINE__
                                [String.concat ", " err];
                              None
                            end)
                          (env#get_varinfo vid)
                     | _ -> None
                   end
                | _ -> None in
              let lenvalue =
                match len with
                | ArgValue (ParFormal n, ArgNoOffset) ->
                   let arg = List.nth args (n-1) in
                   self#constant_length_value arg
                | NumConstant n -> Some n
                | _ -> None in
              begin
                match (basevar,lenvalue) with
                | (Some v, Some l) ->
                   [make_c_cmd
                      (ASSIGN_SYM (v, SYM (new symbol_t ~atts:[fname; l#toString]
                                             "initialized-range")))]
                | _ -> []
              end
           | _ -> []) pcs)

  method private get_freed_exp_indices args sideeffects=
    List.fold_left (fun acc (se, _) ->
        match acc with
        | None -> None
        | _ ->
           match se with
           | XPreservesAllMemoryX l ->
              let args =
                List.map (fun t ->
                    match t with
                    | ArgValue (ParFormal n,ArgNoOffset) ->
                       Some (List.nth args (n-1))
                    | _ -> None) l in
              if List.for_all
                   (fun a -> match a with Some _ -> true | _ -> false) args then
                Some (List.map (fun a ->
                    match a with
                    | Some a -> cd#index_exp a
                    | _ -> raise (CCHFailure (STR "Internal error"))) args)
              else
                None
           | _ -> acc) (Some []) sideeffects

  (* Out-parameter postconditions XInitialized (ArgAddressedValue (arg n,
     ArgNoOffset)), or of a field f of that object (ArgFieldOffset (f,
     ArgNoOffset), e.g., stat: buf->st_mode), of the callee (library summary, 
     or contract of an external
     function, e.g., from chkc_initializes): the (scalar) locations of the
     object addressed by argument n (&lval) are assigned a post-initialized
     symbol (CCHPostInitializedSymbol). If the callee has an error
     discriminator (error postcondition on the return value), the
     postcondition holds only in the success outcome; the symbol then carries
     the success condition on the call's function-return-value variable,
     resolved by the initialization checker with the facts at the proof
     obligation. Arrays and unions are not covered (their locations are not
     made initialized). *)
  method private get_outparam_post_assigns
                   (fname: string)
                   (fvid: int)
                   (args: exp list)
                   (fnargs: xpr_t list): nested_cmd_t list =
    let (pcs, epcs) =
      match get_function_summary fname with
      | Some fs ->
         (List.map fst fs.fs_postconditions,
          List.map fst fs.fs_error_postconditions)
      | None ->
         if CCHFileContract.file_contract#has_function_contract fname then
           let fc = CCHFileContract.file_contract#get_function_contract fname in
           (fc#get_postconditions, fc#get_error_postconditions)
         else
           ([], []) in
    (* conditional postconditions apply only if their guard holds for the
       arguments of this call *)
    let pcs = CCHExternalPredicate.resolve_xconditionals args pcs in
    let outparams =
      List.filter_map (fun pc ->
          match pc with
          | XInitialized
            (ArgAddressedValue (ArgValue (ParFormal n, ArgNoOffset), ArgNoOffset))
               when n >= 1 && n <= List.length args -> Some (n, None)
          | XInitialized
            (ArgAddressedValue
               (ArgValue (ParFormal n, ArgNoOffset),
                ArgFieldOffset (f, ArgNoOffset)))
               when n >= 1 && n <= List.length args -> Some (n, Some f)
          | _ -> None) pcs in
    match outparams with
    | [] -> []
    | _ ->
       match CCHPostInitializedSymbol.success_condition epcs with
       | None ->
          begin
            log_diagnostics_result
              ~tag:"get_outparam_post_assigns"
              ~msg:env#get_functionname
              __FILE__ __LINE__
              ["error postconditions of " ^ fname ^ " not supported: "
               ^ "out-parameter postconditions not applied"];
            []
          end
       | Some cond ->
          let vinfo = TR.tget_ok (fdecls#get_varinfo_by_vid fvid) in
          let rvindex =
            match cond with
            | CCHPostInitializedSymbol.Always -> -1
            | _ ->
               let fnxargs = List.map (orakel#get_external_value context) fnargs in
               let frVar =
                 env#mk_function_return_value location context vinfo fnxargs in
               frVar#getName#getSeqNumber in
          let rec strip_casts e =
            match e with CastE (_, e') -> strip_casts e' | _ -> e in
          (* the scalar locations of the object designated by lval *)
          let rec leaves (depth: int) ((host, off) as lval: lval): lval list =
            if depth > 4 then
              []
            else
              match type_of_lval fdecls lval with
              | Ok ty ->
                 (match fenv#get_type_unrolled ty with
                  | TInt _ | TFloat _ | TPtr _ | TEnum _ -> [lval]
                  | TComp (ckey, _) ->
                     let cinfo = fenv#get_comp ckey in
                     if cinfo.cstruct then
                       List.concat_map (fun (f: fieldinfo) ->
                           leaves
                             (depth + 1)
                             (host,
                              add_offset off
                                (Field ((f.fname, f.fckey), NoOffset))))
                         cinfo.cfields
                     else
                       []
                  | _ -> [])
              | Error _ -> [] in
          (* the object designated by lval, or its field f *)
          let target (field: string option) ((host, off) as lval: lval)
              : lval option =
            match field with
            | None -> Some lval
            | Some f ->
               match type_of_lval fdecls lval with
               | Ok ty ->
                  (match fenv#get_type_unrolled ty with
                   | TComp (ckey, _) ->
                      let cinfo = fenv#get_comp ckey in
                      if cinfo.cstruct
                         && List.exists (fun (fi: fieldinfo) -> fi.fname = f)
                              cinfo.cfields then
                        Some (host, add_offset off (Field ((f, ckey), NoOffset)))
                      else
                        None
                   | _ -> None)
               | Error _ -> None in
          let ictxt = ccontexts#index_context context in
          List.concat_map (fun (n, field) ->
              match strip_casts (List.nth args (n - 1)) with
              | AddrOf lval0 ->
                 (match target field lval0 with
                  | None ->
                     begin
                       log_diagnostics_result
                         ~tag:"get_outparam_post_assigns"
                         ~msg:env#get_functionname
                         __FILE__ __LINE__
                         ["field " ^ (Option.value field ~default:"")
                          ^ " of argument " ^ (string_of_int n) ^ " of "
                          ^ fname ^ " not found: postcondition not applied"];
                       []
                     end
                  | Some lval ->
                 List.concat_map (fun lv ->
                     let v = exp_translator#translate_lhs context lv in
                     if v#isTmp then
                       []
                     else
                       let (priorindex, priorcopy) =
                         match cond with
                         | CCHPostInitializedSymbol.Always -> (-1, [])
                         | _ ->
                            (* the state of the location before the call,
                               kept for the error outcome *)
                            let prior =
                              env#mk_augmentation_variable
                                ("$outparam-prior$"
                                 ^ (string_of_int v#getName#getSeqNumber))
                                "outparam_prior" ictxt SYM_VAR_TYPE in
                            (prior#getName#getSeqNumber,
                             [make_c_cmd (ASSIGN_SYM (prior, SYM_VAR v))]) in
                       let sym =
                         CCHPostInitializedSymbol.to_symbol {
                             pi_callee = fname;
                             pi_callee_vid = fvid;
                             pi_line = location.line;
                             pi_arg = n;
                             pi_rv_index = rvindex;
                             pi_prior_index = priorindex;
                             pi_condition = cond;
                             pi_field = field } in
                       priorcopy @ [make_c_cmd (ASSIGN_SYM (v, SYM sym))])
                   (leaves 0 lval))
              | _ -> []) outparams

  (* Formatted input (scanf family; side effect formatted-input(arg n), with
     arg n the format string): the objects addressed by the arguments after
     n may be written (memory effect); the k-th of them (k = 1, 2, ...) is
     initialized if the return
     value is at least k (C11 7.21.6.2p16: the number of input items
     assigned, or EOF before the first conversion). This is sound with
     suppressed assignments (%*d takes no argument) and with %n (stores
     without being counted): an argument at position k is the target of at
     most the k-th counted assignment, and if the return value is at least
     k, all arguments up to that assignment have been written. The target
     locations are those of the earlier unconditional translation; each gets
     a post-initialized symbol with condition return >= k, and the state
     before the call is kept for the outcome where the condition fails. *)
  method private get_formatted_input_assigns
                   (fname: string)
                   (fvid: int)
                   (args: exp list)
                   (fnargs: xpr_t list)
                   (n: int): nested_cmd_t list =
    let vinfo = TR.tget_ok (fdecls#get_varinfo_by_vid fvid) in
    let fnxargs = List.map (orakel#get_external_value context) fnargs in
    let frVar = env#mk_function_return_value location context vinfo fnxargs in
    let rvindex = frVar#getName#getSeqNumber in
    let ictxt = ccontexts#index_context context in
    let target (arg: exp): variable_t option =
      match arg with
      | AddrOf lval | StartOf lval ->
         let v = exp_translator#translate_lhs context lval in
         if v#isTmp then None else Some v
      | _ ->
         (match exp_translator#translate_exp context arg with
          | XVar v when env#is_memory_address v ->
             let memaddress = env#get_memory_reference v in
             if memaddress#is_stack_reference then
               Some memaddress#get_stack_address_var
             else if memaddress#is_global_reference then
               Some memaddress#get_global_address_var
             else
               None
          | _ -> None) in
    List.concat
      (List.mapi (fun i0 arg ->
           let argix = i0 + 1 in
           if argix <= n then
             []
           else
             match target arg with
             | None -> []
             | Some v ->
                let k = argix - n in
                let prior =
                  env#mk_augmentation_variable
                    ("$outparam-prior$" ^ (string_of_int v#getName#getSeqNumber))
                    "outparam_prior" ictxt SYM_VAR_TYPE in
                let sym =
                  CCHPostInitializedSymbol.to_symbol {
                      pi_callee = fname;
                      pi_callee_vid = fvid;
                      pi_line = location.line;
                      pi_arg = argix;
                      pi_rv_index = rvindex;
                      pi_prior_index = prior#getName#getSeqNumber;
                      pi_condition = CCHPostInitializedSymbol.InRange (Some k, None);
                      pi_field = None } in
                [make_c_cmd (ASSIGN_SYM (prior, SYM_VAR v));
                 make_c_cmd (ASSIGN_SYM (v, SYM sym))]) args)

  method private havoc_errno_write =
      let unknownSym = CCHErrnoWritePredicateSymbol.to_symbol CCHErrnoWritePredicateSymbol.Unknown in
      List.map (fun v -> make_c_cmd (ASSIGN_SYM (v, SYM unknownSym))) env#get_errno_write_vars

  method private get_errno_sideeffect
                  (fname: string)
                  (postconditions: annotated_xpredicate_t list * annotated_xpredicate_t list)
                  (optrvar: variable_t option) =
    let (pcs, epcs) = postconditions in

    if not (is_library_function fname) then
      self#havoc_errno_write
    else

    let non_errno_pcs, non_errno_epcs =
          List.filter is_not_writes_errno pcs, List.filter is_not_writes_errno epcs in

    let rv_interval op c =
      match op with
      | Eq -> (Some c#toInt, Some c#toInt)
      | Lt -> (None, Some (c#toInt - 1))
      | Le -> (None, Some c#toInt)
      | Gt -> (Some (c#toInt + 1), None)
      | Ge -> (Some c#toInt, None)
      | _ -> (None, None)
    in

    (* We want to make sure that the success and failure cases are disjoint, otherwise
       we may be able to prove that errno was written in the success case even though it wasn't specified.
       This is almost certainly an error in the specification, but we don't want that error to propagate here. *)
    let success_no_write p = List.exists (disjoint p) non_errno_pcs in

    let errno_sideeffect =
      if has_writes_errno epcs then
        match optrvar, non_errno_epcs with
        | Some rvar, [XNull ReturnValue, _ as p] when success_no_write p ->
            let idx = rvar#getName#getSeqNumber in
            let idxNullSym = CCHErrnoWritePredicateSymbol.to_symbol (CCHErrnoWritePredicateSymbol.VarNull idx) in
            [ make_c_cmd (ASSIGN_SYM (env#get_errno_write_var context, SYM idxNullSym)) ]

        | Some rvar, [XRelationalExpr (op, ReturnValue, NumConstant c), _ as p] when success_no_write p ->
            let (lb, ub) = rv_interval op c in
            let idx = rvar#getName#getSeqNumber in
            let idxNullSym = CCHErrnoWritePredicateSymbol.to_symbol (CCHErrnoWritePredicateSymbol.VarInt(idx, lb, ub)) in
            [ make_c_cmd (ASSIGN_SYM (env#get_errno_write_var context, SYM idxNullSym)) ]

        |  _ ->
            []
      else
        []

      in errno_sideeffect

  method private get_sideeffect
                   (fname:string)
                   (fvid:int)
                   (args:exp list)
                   (fnargs:xpr_t list)
                   optrvar
                   =
    let vinfo = TR.tget_ok (fdecls#get_varinfo_by_vid fvid) in
    let (pcs, epcs) = get_postconditions env#get_functionname (Some fname) context in
    let errno_sideeffect = self#get_errno_sideeffect fname (pcs, epcs) optrvar in
    let sideeffects = get_sideeffects env#get_functionname (Some fname) context in
    let _ =
      log_diagnostics_result
        ~tag:"get_sideeffect:sym"
        ~msg:env#get_functionname
        __FILE__ __LINE__
        ["side effects: " ^
           (String.concat ", " (List.map annotated_xpredicate_to_string sideeffects))] in
    let (sitevars,xsitevars) = env#get_site_call_vars context in
    let fnzargs = List.map (fun _ -> None) fnargs in
    let zsevar =
      env#mk_function_sideeffect_value
        location context vinfo fnzargs 0 (TVoid []) in
    let xexpindices = self#get_freed_exp_indices args sideeffects in
    let xexpindices = match xexpindices with Some l -> l | _ -> [] in
    let sitesym =
      new symbol_t
        ~atts:((string_of_int location.line)
               :: (List.map string_of_int xexpindices))
        ~seqnr:zsevar#getName#getSeqNumber fname in
    let entrysym = env#get_p_entry_sym in
    let sitevarassigns =
      make_c_cmd_block (List.map (fun sitevar ->
          make_c_cmd (ASSIGN_SYM (sitevar, SYM entrysym))) sitevars) in
    let xsitevarassigns =
      make_c_branch
        ([(List.map (fun xsitevar ->
               make_c_cmd (ASSIGN_SYM (xsitevar, SYM sitesym))) xsitevars)]
         @ [[make_c_cmd SKIP]]) in
    let seeffects =
    List.concat
      (List.map (fun (se,_) ->
           match se with
           | XBlockWrite _ ->
              (* Initialization domain: a block write cannot make a location
                 uninitialized (a location written is initialized, one not
                 written keeps its state), so nothing is abstracted; in
                 particular the initialization recorded by an
                 initialized-range postcondition of the same call (memset,
                 memcpy) is kept. Initialization is a postcondition:
                 see get_postconditions and get_outparam_post_assigns. *)
              []

           | XFormattedInput (ArgValue (ParFormal n, ArgNoOffset)) ->
              self#get_formatted_input_assigns fname fvid args fnargs n
           | _ -> []) sideeffects) in
    sitevarassigns :: xsitevarassigns :: errno_sideeffect @ seeffects

end


class sym_pointersets_call_translator_t
        (env:c_environment_int)
        (orakel:orakel_int)
        (exp_translator:exp_translator_int):call_translator_int =
object (self)

  val mutable context = mk_program_context ()
  val fdecls = env#get_fdecls
  val mutable location = unknown_location
  val memregmgr = env#get_variable_manager#memregmgr

  method translate
           (ctxt:program_context_int)
           (loc:location)
           (lhs:lval option)
           (f:exp)
           (args:exp list): nested_cmd_t list traceresult =
    let _ = context <- ctxt in
    let _ = location <- loc in
    match f with
    | Lval (Var (fname,fvid), NoOffset) ->          (* direct call *)
       let fnargs = List.map (exp_translator#translate_exp ctxt) args in
       let sideeffects = self#get_sideeffects fname loc fvid args in
       let callop =
         make_c_cmd
           (OPERATION
              { op_name = new symbol_t ~atts:[fname] "call";
                op_args = [] }) in
       if call_does_not_return env#get_functionname (Some fname) context  then
         let _ =
           chlog#add
             "call does not return"
             (LBLOCK [STR env#get_functionname; STR ": "; STR fname]) in
         Ok ([make_c_cmd (ASSERT FALSE)])
       else
         let rcode = match lhs with
           | None -> []
           | Some lval ->
              match type_of_lval fdecls lval with
              | Ok (TPtr _) ->
                 let rvar = exp_translator#translate_lhs context lval in
                 self#get_post_assigns fname fvid rvar fnargs
              | _ -> [] in
         Ok ((callop :: rcode) @ sideeffects)
    | _ ->                                         (* indirect call *)
       let callop =
         make_c_cmd
           (OPERATION
              { op_name = new symbol_t ~atts:[p2s (exp_to_pretty f)]
                            "indirect call";
                op_args = [] }) in
       (* callee unknown (the symbolic domains do not resolve function
          pointers): lhs, argument regions and globals are abstracted *)
       Ok (callop :: (unknown_call_abstracts env exp_translator context lhs args))

  method private get_post_assigns
                   (fname:string)
                   (fvid:int)
                   (rvar:variable_t)
                   (args:xpr_t list) =
    let vinfo = TR.tget_ok (fdecls#get_varinfo_by_vid fvid) in
    let fnxargs = List.map (orakel#get_external_value context) args in
    let frVar = env#mk_function_return_value location context vinfo fnxargs in
    let region = memregmgr#mk_external_region_sym frVar in
    let defaultassign () =
      let assign = make_c_cmd (ASSIGN_SYM (rvar, SYM region)) in
      let nullsym = memregmgr#mk_null_sym region#getSeqNumber in
      let nullassign = make_c_cmd (ASSIGN_SYM (rvar, SYM nullsym)) in
      [make_c_branch [[assign]; [nullassign]]] in
    let summary = get_function_summary fname in
    match summary with
    | Some summary ->
       let postassigns =
         self#get_summary_post_assigns fname summary rvar region frVar args in
       begin
         match postassigns with
         | Some assigns -> assigns
         | _ -> defaultassign ()
       end
    | _ -> defaultassign ()

  method private get_summary_post_assigns
                   (fname:string)
                   (summary:function_summary_t)
                   (rvar:variable_t)               (* local return variable *)
                   (region:symbol_t)
                   (frVar:variable_t)              (* symbolic return value *)
                   (fnargs:xpr_t list) =
    let hasnull =
      List.exists (fun (pc, _) ->
          match pc with XNull ReturnValue -> true | _ -> false)
        summary.fs_error_postconditions in
    let notnull =
      List.exists (fun (pc, _) ->
          match pc with XNotNull ReturnValue -> true | _ -> false)
        summary.fs_postconditions in
    let bufptr =
      List.fold_left (fun acc (pc,_) ->
          match acc with
          | Some _ -> acc
          | _ ->
             match pc with
             | XBuffer (ReturnValue, ArgValue (ParFormal n, ArgNoOffset)) ->
                Some  (List.nth fnargs (n-1))
             | XBuffer (ReturnValue, _) ->
                Some random_constant_expr
             | _ -> acc) None summary.fs_postconditions in

    let newmemory =
      List.exists (fun (pc, _) ->
          match pc with
          | XNewMemory ReturnValue -> true
          | _ -> false) summary.fs_postconditions in

    let argreturn =
      List.fold_left (fun acc (pc, _) ->
          match acc with
          | Some _ -> acc
          | _ ->
             match pc with
             | XRelationalExpr
               (Eq, ReturnValue, ArgValue (ParFormal n, ArgNoOffset))
               | XRelationalExpr
                   (Eq,
                    Region(ReturnValue),
                    Region(ArgValue (ParFormal n, ArgNoOffset))) ->
                let arg = List.nth fnargs (n-1) in
                begin
                  match arg with
                  | XVar v -> Some (SYM_VAR v)
                  | _ -> acc
                end
             (* | XExternalStateValue (ReturnValue, ExternalState name) ->
                let lhs = env#mk_external_state_variable name SYM_VAR_TYPE in
                let regions = orakel#get_regions context (XVar lhs) in
                let basevars =
                  List.map (fun r ->
                      let memreg = memregmgr#get_memory_region r#getSeqNumber in
                      memreg#get_memory_base) regions in
                acc *)
             | _ -> acc) None summary.fs_postconditions in

    let with_null_branch cmd =
      let nullsym = memregmgr#mk_null_sym region#getSeqNumber in
      let nullassign = make_c_cmd (ASSIGN_SYM (rvar, SYM nullsym)) in
      [make_c_branch [[cmd]; [nullassign]]] in

    match (bufptr,newmemory) with         (* TBD: redo memory regions *)
    | (Some _size, true) ->
       let memsym =
         if newmemory then
           memregmgr#mk_external_region_sym frVar
         else
           raise
             (CCHFailure
                (LBLOCK [
                     STR "Unexpected type of allocation by ";
                     STR "library function ";
                     STR fname])) in
       let memassign = make_c_cmd (ASSIGN_SYM (rvar, SYM memsym)) in
       (* the region symbol alone means not null (see the not-null checker,
          regions_implies_safe): without a not-null postcondition the null
          branch is kept *)
       Some (if hasnull || not notnull then
               with_null_branch memassign
             else
               [memassign])
    | _ ->
       match argreturn with
       | Some arg ->
          let argassign = make_c_cmd (ASSIGN_SYM (rvar, arg)) in
          Some (if hasnull then with_null_branch argassign else [argassign])
       | _ ->
          if notnull then
            let defassign = make_c_cmd (ASSIGN_SYM (rvar, SYM region)) in
            Some (if hasnull then with_null_branch defassign else [defassign])
          else
            let pcs =
              summary.fs_postconditions @ summary.fs_error_postconditions in
            begin
              (match pcs with
               | [] -> ()
               | _ ->
                  chlog#add
                    "unused region postconditions"
                    (LBLOCK [
                         STR fname;
                         STR " @ ";
                         INT location.line;
                         STR ": ";
                         pretty_print_list
                           pcs (fun (pc,_) -> STR (xpredicate_tag pc))
                           "[" "," "]"]));
              None
            end

  method private get_sideeffects
                   (fname:string)
                   (_loc: location)
                   (_fvid:int)
                   (args:exp list) =
    let sideeffects = get_sideeffects env#get_functionname (Some fname) context in
    let rec compose_offset base offset =
      match base with
      | NoOffset -> offset
      | Field (fuse, NoOffset) -> Field (fuse,offset)
      | Field (fuse, foffset) -> Field (fuse, compose_offset foffset offset)
      | Index _ ->
         begin
           ch_error_log#add
             "compose offset"
             (LBLOCK [
                  STR "base: ";
                  offset_to_pretty base;
                  STR "; offset: ";
                  offset_to_pretty offset]);
           NoOffset
         end in
    let rec cancel_se_struct arg baseoffset comp  =
      List.fold_left (fun acc f ->
          let foffset = Field ((f.fname,f.fckey), NoOffset)  in
          let offset = compose_offset baseoffset foffset in
          let lhs = exp_translator#translate_lhs context (Mem arg, offset) in
          if lhs#isTmp then
            let memoryvars = env#get_memory_variables in
            let _ =
              log_diagnostics_result
                ~tag:"abstract memory variables"
                ~msg:env#get_functionname
                __FILE__ __LINE__
                (List.map (fun v -> p2s v#toPretty) memoryvars) in
            [make_c_cmd (ABSTRACT_VARS memoryvars)]
          else
            let cancel = make_c_cmd (ABSTRACT_VARS [lhs]) in
            let _ =
              log_diagnostics_result
                ~tag:"abstract memory variables"
                ~msg:env#get_functionname
                __FILE__ __LINE__
                [p2s lhs#toPretty] in
            let subcancels =
              match fenv#get_type_unrolled f.ftype with
              | TComp (ckey,_) ->
                 let comp = fenv#get_comp ckey in
                 cancel_se_struct arg offset comp
              | _ -> []  in
            (cancel :: subcancels) @ acc) [] comp.cfields in
    let seeffects =
      List.concat
        (List.map (fun (se,_) ->
             match se with
             | XBlockWrite (ArgValue (ParFormal n, ArgNoOffset), _)
                  when Option.is_none (block_write_arg env args n) -> []
             | XBlockWrite (ArgValue (ParFormal n, ArgNoOffset), _) ->
                let arg = List.nth args (n - 1) in
                let regionabstract =
                  arg_written_abstract env exp_translator context arg in
                let lhs =
                  exp_translator#translate_lhs context (Mem arg, NoOffset) in
                regionabstract @
                if lhs#isTmp then
                  let memoryvars = env#get_memory_variables in
                  let _ =
                    log_diagnostics_result
                      ~tag:"abstract memory variables"
                      ~msg:env#get_functionname
                      __FILE__ __LINE__
                      (List.map (fun v -> p2s v#toPretty) memoryvars) in
                  [make_c_cmd (ABSTRACT_VARS memoryvars)]
                else
                  let ty = fenv#get_type_unrolled (env#get_variable_type lhs) in
                  let cancel = make_c_cmd (ABSTRACT_VARS [lhs]) in
                  let _ =
                    log_diagnostics_result
                      ~tag:"abstract memory variables"
                      ~msg:env#get_functionname
                      __FILE__ __LINE__
                      [p2s lhs#toPretty] in
                  let subcancels =
                    match ty with
                    | TComp (ckey, _) ->
                       let comp = fenv#get_comp ckey in
                       cancel_se_struct arg NoOffset comp
                    | _ ->
                       [] in
                  cancel :: subcancels
             | XInitializesExternalState (ExternalState name,
                                          ArgValue (ParFormal n, ArgNoOffset)) ->
                let arg = List.nth args (n - 1) in
                let effects =
                  match arg with
                  | CastE (_, Const (CInt (i64, _, _)))
                       when (Int64.compare i64 Int64.zero) = 0 -> []
                  | _ ->
                     let xarg = exp_translator#translate_exp context arg in
                     let lhs = env#mk_external_state_variable name SYM_VAR_TYPE in
                     (match xarg with
                      | XVar v ->
                         let sym = memregmgr#mk_stack_region_sym v in
                         [make_c_cmd (ASSIGN_SYM (lhs, SYM sym))]
                      | XConst (SymSet [s]) ->
                         [make_c_cmd (ASSIGN_SYM (lhs, SYM s))]
                      | _ -> []) in
                effects

             | _ -> []) sideeffects) in
    (* Without a library summary, the side effects (callsite
       post-assumptions, if any) need not cover all arguments: the objects
       addressed by the arguments are abstracted first, as in the numerical
       call translator. Globals are abstracted unless protected by a
       contract (see global_abstracts). A functional callee modifies
       nothing. *)
    let argabstracts =
      match get_function_summary fname with
      | Some _ -> []
      | None when declared_functional env (Some fname) context -> []
      | None -> arg_written_abstracts env exp_translator context args in
    argabstracts
    @ (frame_abstracts env (Some fname) context args)
    @ seeffects
    @ (global_abstracts env (Some fname) context args)
end


class stateset_call_translator_t
        (env:c_environment_int)
        (_orakel:orakel_int)
        (exp_translator:exp_translator_int):call_translator_int =
object (self)

  val mutable context = mk_program_context ()
  val fdecls = env#get_fdecls
  val mutable location = unknown_location
  val memregmgr = env#get_variable_manager#memregmgr

  method translate
           (ctxt:program_context_int)
           (loc:location)
           (lhs:lval option)
           (f:exp)
           (args:exp list): nested_cmd_t list traceresult =
    let _ = context <- ctxt in
    let _ = location <- loc in
    let tmpProvider = fun () -> env#mk_sym_temp in
    let cstProvider = fun (n:numerical_t) -> env#mk_num_constant n in
    match f with
    | Lval (Var (fname, fvid), NoOffset) ->
       let* vinfo = fdecls#get_varinfo_by_vid fvid in
       let fnargs = List.map (exp_translator#translate_exp ctxt) args in
       let fnxargs = List.map (fun x -> Some x) fnargs in
       let frVar = env#mk_function_return_value location context vinfo fnxargs in
       let argassigns =
         List.map (fun x ->
             let tmp = env#mk_num_temp in
             let (rhscode, numexp) = xpr2numexpr tmpProvider cstProvider x in
             let assign = make_c_cmd (ASSIGN_NUM (tmp, numexp)) in
             (tmp, [rhscode; assign])) fnargs in
       let argtmpvars = List.map fst argassigns in
       let argassigns = List.concat (List.map snd argassigns) in
       let callop =
         make_c_cmd
           (OPERATION
              { op_name = new symbol_t ~atts:[fname] "call";
                op_args =
                  List.map (fun v -> (v#getName#getBaseName, v, READ))
                    argtmpvars }) in
      let callop = make_c_cmd_block [callop] in
      let rcode =
        match lhs with
        | None -> []
        | Some lval ->
           let rvar = exp_translator#translate_lhs context lval in
           let assign = make_c_cmd (ASSIGN_SYM (rvar, SYM_VAR frVar)) in
           let postconditions = self#get_postconditions fname in
           let postassert =
             self#get_post_assert postconditions fname fvid rvar fnargs in
           [assign; postassert] in
      let assertfail =
        if is_assert_fail_function fname then
          make_c_cmd (ASSERT FALSE)
        else
          make_c_nop () in
      let sideeffects = self#get_sideeffects fname fvid args fnxargs in
      Ok (argassigns @ [callop; assertfail; sideeffects] @ rcode)
    | _ ->
       Ok []

  method private get_post_assert
                   (postconditions:annotated_xpredicate_t list * annotated_xpredicate_t list)
                   (fname:string)
                   (_fvid:int)
                   (rvar:variable_t)
                   (_args:xpr_t list) =
    let make_post_assert (pc,_) =
      match pc with
      | XPolicyValue (ReturnValue,pname,optname) ->
         let _ =
           chlog#add
             "initialize policy value"
             (LBLOCK [
                  STR env#get_functionname;
                  STR ": ";
                  STR fname;
                  STR ", policy: ";
                  STR pname]) in
         [make_c_cmd
            (DOMAIN_OPERATION
               (["state sets"],
                { op_name = new symbol_t "initialize" ~atts:[pname];
                  op_args = [(rvar#getName#getBaseName, rvar, READ)] }))]
         @ (match optname with
            | Some tname ->
               [make_c_cmd
                  (DOMAIN_OPERATION
                     ( ["state sets"],
                       { op_name = new symbol_t tname ~atts:[pname];
                         op_args = [(rvar#getName#getBaseName, rvar, READ)] }))]
            | _ -> [])
      | _ -> [] in
    let make l = List.concat (List.map make_post_assert l) in
    match postconditions with
    | (pl, _) ->     (* ignore error postconditions for now *)
       make_c_cmd_block (make pl)

  method private get_sideeffects
                   (fname:string)
                   (_fvid:int)
                   (_fnargs:exp list)
                   (fnxargs: (xpr_t option) list) =
    let cmds =
      match get_function_summary fname with
      | Some summary ->
         List.concat
           (List.map (fun (se,_) ->
                match se with
                | XPolicyTransition
                  (ArgValue (ParFormal n,ArgNoOffset),policyname,transitionname) ->
                   let xarg = List.nth fnxargs (n-1) in
                   begin
                     match xarg with
                     | Some (XVar v) when not v#isTmp ->
                        let _ =
                          chlog#add
                            "perform policy transition"
                            (LBLOCK [
                                 STR env#get_functionname;
                                 STR ": ";
                                 STR fname;
                                 STR ", policy: ";
                                 STR policyname;
                                 STR ", transition: ";
                                 STR transitionname;
                                 STR ", variable: ";
                                 v#toPretty]) in
                        [make_c_cmd
                            (DOMAIN_OPERATION
                               ( ["state sets"],
                                 { op_name =
                                     new symbol_t transitionname ~atts:[policyname];
                                   op_args = [(v#getName#getBaseName, v, READ)] }))]
                     | _ -> []
                   end
                | _ -> []) summary.fs_sideeffects)
      | _ -> [] in
    make_c_cmd_block cmds

  method private get_postconditions (fname:string) =
    get_postconditions env#get_functionname (Some fname) context

end


let get_num_call_translator = new num_call_translator_t

let get_sym_call_translator = new sym_call_translator_t

let get_valueset_call_translator = new valueset_call_translator_t

let get_sym_pointersets_call_translator = new sym_pointersets_call_translator_t

let get_stateset_call_translator = new stateset_call_translator_t
