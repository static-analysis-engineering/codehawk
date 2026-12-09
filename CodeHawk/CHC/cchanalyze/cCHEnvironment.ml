(* =============================================================================
   CodeHawk C Analyzer
   Author: Henny Sipma
   ------------------------------------------------------------------------------
   The MIT License (MIT)

   Copyright (c) 2005-2020 Kestrel Technology LLC
   Copyright (c) 2020      Henny Sipma
   Copyright (c) 2021-2026 Aarno Labs LLC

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
open CHPretty
open CHStack
open CHNumerical
open CHLanguage
open CHOnlineCodeSet

(* chutil *)
open CHLogger
open CHTraceResult

(* xprlib *)
open XprTypes

(* cchlib *)
open CCHBasicTypes
open CCHBasicUtil
open CCHContext
open CCHLibTypes
open CCHFileEnvironment
open CCHTypesToPretty
open CCHTypesUtil
open CCHUtilities

(* cchpre *)
open CCHMemoryBase
open CCHPreTypes
open CCHProofScaffolding

(* cchanalyze *)
open CCHAnalysisTypes

module EU = CCHEngineUtil
module H = Hashtbl
module TR = CHTraceResult


let p2s = CHPrettyUtil.pretty_to_string

let eloc (line: int): string = __FILE__ ^ ":" ^ (string_of_int line)
let elocm (line: int): string = (eloc line) ^ ": "


module NumericalCollections = CHCollections.Make
  (struct
    type t = numerical_t
    let compare x y = x#compare y
    let toPretty n = n#toPretty
   end)

module ProgramContextCollections =
  CHCollections.Make
    (struct
      type t = program_context_int
      let compare c1 c2 = c1#compare c2
      let toPretty c = c#toPretty
    end)


let fenv = CCHFileEnvironment.file_environment

let is_errno_location_call (e:exp): bool =
  match e with
  | Lval (Var ("__errno_location", _), NoOffset) -> true
  | _ -> false

(* This collects all temps that are assigned by calls to __errno_location()*)
class errno_collector_t =
object
  inherit CCHTypesTransformer.block_walker_t
  val errno_pointers = new CHUtils.IntCollections.set_t
  method errno_pointers = errno_pointers#toList

  method! walk_instr (i:instr) =
    match i with
    | Call (Some (Var x, _), f, [], _) when is_errno_location_call f ->
      errno_pointers#add (snd x);
    | _ -> ()
end


(* Library functions that may keep a pointer argument beyond the call, so that
   the pointed-to object can be read or written by later calls (strtok writes
   into the string of an earlier call, stdio writes into a setbuf buffer, a
   thread receives its argument). The address of a local passed to one of
   them escapes. *)
let capturing_library_functions = [
    "strtok"; "strtok_r"; "setbuf"; "setvbuf"; "setbuffer"; "setlinebuf";
    "pthread_create"; "pthread_setspecific"; "putenv"; "aio_read";
    "aio_write"; "lio_listio"; "atexit"; "on_exit"; "signal"; "sigaction";
    "makecontext"; "setcontext"; "swapcontext"; "longjmp"; "siglongjmp"]


(* A library function with a summary is trusted not to keep its pointer
   arguments beyond the call, except for the functions listed above. *)
let is_noncapturing_library_function (fname: string): bool =
  let has_summary =
    if file_environment#has_external_header fname then
      let header = file_environment#get_external_header fname in
      CCHFunctionSummary.function_summary_library#has_summary header fname
    else
      CCHFunctionSummary.function_summary_library#has_builtin_summary fname in
  has_summary && not (List.mem fname capturing_library_functions)


(* Escape analysis (flow-insensitive, syntactic): collects the locals
   (including formals) whose address may be stored where a callee can reach
   it. The address of a local does not escape when it is dereferenced
   directly (possibly after pointer arithmetic or casts), or occurs only in an
   unevaluated sizeof/alignof operand. Every other occurrence (assignment,
   return, comparison, inline assembly operand, argument of a call) is an
   escape, except for the arguments of direct calls below.

   Direct calls: the address of a local passed directly as argument j (f(&x),
   f(&x.fld), f(arr), possibly with casts or pointer arithmetic) does not
   escape if the callee has captures(j, none) (CCHCalleeCaptures: library
   summary, declared captures of an exported function in this file, file
   contract, or the guarantee inferred for an application function), or
   captures(j, ret) and the result of the call is discarded. Writes through
   the argument during the call itself are covered by the write frame of the
   callee in the call translator (arg_written_abstracts, or the side effects
   of the summary); the captures remove the abstraction at the later calls
   only. A copy of the address (q = &x; f(q)) remains an escape. Each
   argument is decided separately, so f(&x, &x) makes x escape if either
   parameter may capture.

   A library function with a summary but without captures for the parameter
   keeps the earlier rule (the address does not escape, unless the function
   is in capturing_library_functions), but only if the result is discarded
   or is not a pointer: a pointer result may be derived from the argument
   (strchr, getcwd, inet_ntop, ...), and writes through it are not
   attributed to the local.

   Every use of the captures of a callee that keeps a local from escaping is
   recorded (relaxations): the invariants of the function depend on it, and
   the proof obligations discharged by those invariants carry no dependency
   on it, so it is recorded for the function as a whole (function api, frame
   assumptions). *)
class escape_collector_t
        (caller: string) (fdecls: cfundeclarations_int) (localvids: int list) =
object (self)
  inherit CCHTypesTransformer.block_walker_t as super

  val escaped = new CHUtils.IntCollections.set_t
  val mutable relaxations: (int * xpredicate_t) list = []

  method escaped = escaped#toList

  method relaxations = List.rev relaxations

  method private escape (vid: int) =
    if List.mem vid localvids then escaped#add vid

  method private exp (e: exp) =
    match e with
    | AddrOf (Var (_, vid), off) | StartOf (Var (_, vid), off) ->
       begin
         self#escape vid;
         self#offset off
       end
    | Lval lv | AddrOf lv | StartOf lv -> self#lval lv
    | SizeOf _ | SizeOfE _ | SizeOfStr _ | AlignOf _ | AlignOfE _ -> ()
    | UnOp (_, e, _) | CastE (_, e) -> self#exp e
    | BinOp (_, e1, e2, _) ->
       begin
         self#exp e1;
         self#exp e2
       end
    | Question (e1, e2, e3, _) ->
       begin
         self#exp e1;
         self#exp e2;
         self#exp e3
       end
    | FnApp (_, e, el) ->
       begin
         self#exp e;
         List.iter (fun o -> match o with Some e -> self#exp e | _ -> ()) el
       end
    | CnApp (_, el, _) ->
       List.iter (fun o -> match o with Some e -> self#exp e | _ -> ()) el
    | _ -> ()

  (* [e] is used as an address that is dereferenced (or passed to a
     non-capturing parameter): a direct address of a local does not escape *)
  method private deref (e: exp) =
    match e with
    | AddrOf (Var _, off) | StartOf (Var _, off) -> self#offset off
    | CastE (_, e) -> self#deref e
    | BinOp ((PlusPI | IndexPI | MinusPI), e1, e2, _) ->
       begin
         self#deref e1;
         self#exp e2
       end
    | _ -> self#exp e

  (* true if [e] is (based on) the address of a local, as recognized by
     deref *)
  method private is_local_address (e: exp) =
    match e with
    | AddrOf (Var (_, vid), _) | StartOf (Var (_, vid), _) ->
       List.mem vid localvids
    | CastE (_, e) -> self#is_local_address e
    | BinOp ((PlusPI | IndexPI | MinusPI), e1, _, _) -> self#is_local_address e1
    | _ -> false

  method private nonescaping_arg (fvid: int) (pc: xpredicate_t) (a: exp) =
    begin
      (if self#is_local_address a
          && not (List.mem (fvid, pc) relaxations) then
         relaxations <- (fvid, pc) :: relaxations);
      self#deref a
    end

  method private lval ((lhost, off): lval) =
    begin
      (match lhost with
       | Var _ -> ()
       | Mem e -> self#deref e);
      self#offset off
    end

  method private offset (off: offset) =
    match off with
    | Index (e, o) ->
       begin
         self#exp e;
         self#offset o
       end
    | Field (_, o) -> self#offset o
    | NoOffset -> ()

  method! walk_rhs (e: exp) = self#exp e

  method! walk_lhs (lv: lval) = self#lval lv

  method! walk_arg (e: exp) = self#exp e

  method! walk_calltarget (e: exp) = self#exp e

  (* complete traversal: block_walker_t skips the bodies of try statements *)
  method! walk_stmtkind (k: stmtkind) =
    match k with
    | TryFinally (b1, b2, _) ->
       begin
         self#walk_block b1;
         self#walk_block b2
       end
    | TryExcept (b1, (il, e), b2, _) ->
       begin
         self#walk_block b1;
         List.iter self#walk_instr il;
         self#exp e;
         self#walk_block b2
       end
    | _ -> super#walk_stmtkind k

  method! walk_instr (i: instr) =
    match i with
    | Call (lhs, (Lval (Var (fname, fvid), NoOffset) as f), args, _) ->
       let discarded = match lhs with None -> true | Some _ -> false in
       let pointer_result =
         match returntype_of_exp fdecls f with
         | Ok rt ->
            (match file_environment#get_type_unrolled rt with
             | TPtr _ -> true
             | _ -> false)
         | Error _ -> true in
       begin
         (match lhs with Some lv -> self#lval lv | None -> ());
         self#exp f;
         List.iteri (fun i0 a ->
             match CCHCalleeCaptures.callee_captures
                     ~caller fname fvid (i0 + 1) with
             | Some (CapNone, pc, _, _) -> self#nonescaping_arg fvid pc a
             | Some (CapReturn, pc, _, _) when discarded ->
                self#nonescaping_arg fvid pc a
             | Some _ -> self#exp a
             | None when is_noncapturing_library_function fname
                         && (discarded || not pointer_result) ->
                self#deref a
             | None -> self#exp a) args
       end
    | Asm (_, _, outputs, inputs, _, _) ->
       begin
         List.iter (fun (_, _, lv) -> self#exp (AddrOf lv)) outputs;
         List.iter (fun (_, _, e) -> self#exp e) inputs
       end
    | _ -> super#walk_instr i
end


class c_environment_t (f:fundec) (varmgr:variable_manager_int):c_environment_int =
object(self)

  val mutable current_location:location = unknown_location

  val scope: scope_t =
    let s = EU.mkScope () in
    begin
      ignore (s#mkVariable (new symbol_t "sizeof_ptr") NUM_VAR_TYPE);
      s
    end

  val errno_temps =
    let coll = new errno_collector_t in
    coll#walk_block (f.sbody);
    coll#errno_pointers

  val escaped_locals =
    let localvids =
      List.map (fun v -> v.vid) (f.sdecls#get_formals @ f.sdecls#get_locals) in
    let coll = new escape_collector_t f.svar.vname f.sdecls localvids in
    begin
      coll#walk_block f.sbody;
      (* the captures used to keep locals from escaping: the invariants of
         the function depend on them *)
      (try
         let fApi = proof_scaffolding#get_function_api f.svar.vname in
         List.iter (fun (fvid, pc) -> fApi#add_frame_assumption fvid pc)
           coll#relaxations
       with
       | CCHFailure p ->
          log_diagnostics_result
            ~tag:"escape analysis: frame assumptions not recorded"
            ~msg:f.svar.vname
            __FILE__ __LINE__
            [CHPrettyUtil.pretty_to_string p]);
      coll#escaped
    end

  val mutable current_stmt_id: int = 0
  val mutable return_var: varinfo option = None
  val return_contexts = new ProgramContextCollections.set_t
  val exit_contexts = new ProgramContextCollections.set_t

  val vmgr = varmgr
  val memregmgr = varmgr#memregmgr

  (* context -> list of augmentation call variables *)
  val callvariables = H.create 3

  (* context -> list of errno call variables *)
  val errno_write_variables = H.create 3

  val p_entry_sym = new symbol_t "$p-entry"

  method get_p_entry_sym = p_entry_sym

  method get_xpr_dictionary = vmgr#vard#xd

  method get_variable_manager = vmgr

  method get_fdecls = f.sdecls

  method get_varinfo (vid:int) = f.sdecls#get_varinfo_by_vid vid

  method get_functionname = f.svar.vname

  method get_scope = scope

  method set_current_stmt_id (id:int) = current_stmt_id <- id

  method get_current_stmt_id = current_stmt_id

  method get_current_stmt_id_label = EU.numbersymbol current_stmt_id "stmt"

  method set_current_location (c_loc:location) =  current_location <- c_loc

  method get_current_location = current_location

  (* requests for proper program variables ------------------------------------- *)

  val chifvars = Hashtbl.create 5        (* indexed by c_variable index *)

  method private add_chifvar (v:c_variable_int) (vt:variable_type_t) =
    if H.mem chifvars v#index then
      H.find chifvars v#index
    else
      let vname = new symbol_t ~seqnr:v#index v#get_name in
      let cvar = scope#mkVariable vname vt in
      begin
        H.add chifvars v#index cvar;
        cvar
      end

  method private has_chifvar index = H.mem chifvars index

  method private get_chifvar index =
    if H.mem chifvars index then H.find chifvars index else
      raise  (CCHFailure (LBLOCK [STR "Variable not found: "; INT index]))

  method mk_program_var (vinfo:varinfo) (offset:offset) (vt:variable_type_t) =
    if vinfo.vglob && vinfo.vaddrof then
      let vtype = type_of_offset self#get_fdecls vinfo.vtype offset in
      self#mk_global_memory_variable vinfo offset vtype vt
    else if vinfo.vaddrof then
      let vtype = type_of_offset self#get_fdecls vinfo.vtype offset in
      self#mk_stack_memory_variable vinfo offset vtype  vt
    else if vinfo.vglob then
      let cvar = vmgr#mk_global_variable vinfo offset in
      self#add_chifvar cvar vt
    else
      let cvar = vmgr#mk_local_variable vinfo offset in
      self#add_chifvar cvar vt

  method register_function_return (typ:typ) (vtype:variable_type_t) =
    match typ with
    | TFun (TVoid _, _, _, _) -> ()
    | TFun (t, _, _, _) -> let _ = self#mk_return_var t vtype in ()
    | _ -> ()

  method add_return_context (c:program_context_int) = return_contexts#add c

  method get_return_contexts = return_contexts#toList

  method add_exit_context (c: program_context_int) = exit_contexts#add c

  method get_exit_contexts = exit_contexts#toList

  method mk_memory_variable (memrefindex:int) (offset:offset) (vt:variable_type_t) =
    (* For a memory variable NoOffset and IndexOffset 0 are semantically equivalent.
       To ensure that only a single variable is created for the two different
       representations, the IndexOffset 0 is chosen.
     *)
    let offset =
      match offset with
      | NoOffset -> mk_constant_index_offset numerical_zero
      | _ -> offset in
    let cvar = vmgr#mk_memory_variable memrefindex offset in
    let chifvar = self#add_chifvar cvar vt in
    let _ =
      log_diagnostics_result
        ~tag:"mk_memory_variable"
        ~msg:self#get_functionname
        __FILE__ __LINE__
        ["memrefindex: " ^ (string_of_int memrefindex);
         "offset: " ^ (p2s (offset_to_pretty offset));
         "vt: " ^ (p2s (variable_type_to_pretty vt));
         "cvar: " ^ (p2s cvar#toPretty);
         "chifvar: " ^ (p2s chifvar#toPretty)] in
    chifvar

  method mk_return_var (typ:typ) (vt:variable_type_t) =
    let cVar = vmgr#mk_return_variable typ in
    self#add_chifvar cVar vt

  method has_return_var =
    H.fold (fun k _v acc ->
        acc ||
          match (vmgr#get_variable k)#get_denotation with
          | ReturnVariable _ -> true | _ -> false) chifvars false

  method get_return_var =
    let result = H.fold (fun k v acc ->
      match acc with Some _ -> acc | _ ->
      match (vmgr#get_variable k)#get_denotation with
      | ReturnVariable _ -> Some v | _ -> None) chifvars None in
    match result with
    | Some v -> v
    | _ -> raise (CCHFailure (LBLOCK [STR "No return variable found"]))

  method get_pointer_variables (vt:variable_type_t) =
    H.fold (fun k v acc ->
        if v#getType = vt then
          if self#is_program_variable v
             && not (vmgr#is_check_variable v#getName#getSeqNumber) then
            match vmgr#get_variable_type k with
            | TPtr _ -> v :: acc
            | _ -> acc
          else
            acc
        else
          acc) chifvars []

  method mk_symbolic_value_var (x:xpr_t) (t:typ) (vt:variable_type_t) =
    let cVar = vmgr#mk_symbolic_value x t in
    self#add_chifvar cVar vt

  method mk_base_variable
           (_v:xpr_t) (_offset:offset) (_typ:typ) (vtype:variable_type_t) =
    self#get_temp vtype   (* TBD, see ref *)

  method mk_formal_ptr_base_variable (vinfo:varinfo) (vt:variable_type_t) =
    let cVar = vmgr#mk_local_variable vinfo NoOffset in
    let chifvar = self#add_chifvar cVar vt in
    let vInit = self#mk_initial_value chifvar vinfo.vtype vt  in
    vInit

  method mk_par_deref_init
           (vinfo:varinfo) (offset:offset) (ttyp:typ) (vt:variable_type_t) =
    let cVar = vmgr#mk_local_variable vinfo NoOffset in
    let chifvar = self#add_chifvar cVar vt in
    (* the initial value of the parameter is the one of register_formal
       (unrolled type); a different type gives a different variable *)
    let vInit =
      self#mk_initial_value
        chifvar (file_environment#get_type_unrolled vinfo.vtype) vt in
    let memref = self#mk_external_reference vInit ttyp in
    let chifmemvar = self#mk_memory_variable memref#index offset vt in
    let chifmemvarinit = self#mk_initial_value chifmemvar ttyp vt in
    let _ =
      log_diagnostics_result
        ~tag:"mk_par_deref_init"
        ~msg:self#get_functionname
        __FILE__ __LINE__
        ["typ: " ^ (p2s (typ_to_pretty ttyp));
         "cVar: " ^ (p2s cVar#toPretty);
         "chifvar: " ^ (p2s chifvar#toPretty);
         "vInit: " ^ (p2s vInit#toPretty);
         "memref: " ^ (p2s memref#toPretty)
         ^ " (index: " ^ (string_of_int memref#index) ^ ")";
         "chifmemvar: " ^ (p2s chifmemvar#toPretty);
         "chifmemvarinit: " ^ (p2s chifmemvarinit#toPretty)] in
    (chifmemvar, chifmemvarinit)

  method mk_array_par_deref
           (vinfo: varinfo) (ttyp: typ) (size: int) (vt: variable_type_t) =
    let cVar = vmgr#mk_local_variable vinfo NoOffset in
    let chifvar = self#add_chifvar cVar vt in
    let vInit =
      self#mk_initial_value
        chifvar (file_environment#get_type_unrolled vinfo.vtype) vt in
    List.init size (fun i ->
        let offset = mk_constant_index_offset (mkNumerical i) in
        let nullattr =
          if self#get_functionname = "main" then NotNull else CanBeNull in
        let memref = vmgr#memrefmgr#mk_external_reference ~nullattr vInit ttyp in
        let chifmemvar = self#mk_memory_variable memref#index offset vt in
        let memvarInit = self#mk_initial_value chifmemvar ttyp vt in
        let memvarInit =
          match ttyp with
          | TPtr (tgttype, _) ->
            let refattr =
              if self#get_functionname = "main" then MutableRef else RawPointer in
             let memref =
               vmgr#memrefmgr#mk_external_reference memvarInit tgttype in
             let memaddr = vmgr#mk_memory_address ~refattr memref#index NoOffset in
             self#add_chifvar memaddr vt
          | _ ->
             memvarInit in
        let _ =
          log_diagnostics_result
            ~tag:"mk_array_par_deref"
            ~msg:self#get_functionname
            __FILE__ __LINE__
            ["typ: " ^ (p2s (typ_to_pretty ttyp));
             "vt: " ^ (p2s (variable_type_to_pretty vt));
             "memref: " ^ (p2s memref#toPretty)
             ^ " (index: " ^ (string_of_int memref#index) ^ ")";
             "chifmemvar: " ^ (p2s chifmemvar#toPretty)] in
        (chifmemvar, memvarInit))

  method mk_struct_par_deref
           (vinfo:varinfo) (ttyp:typ) (ckey:int) (vt:variable_type_t) =
    try
      let cVar = vmgr#mk_local_variable vinfo NoOffset in
      let chifvar = self#add_chifvar cVar vt in
      (* ttyp is the unrolled type of the parameter: the initial value is the
         one of register_formal *)
      let vInit = self#mk_initial_value chifvar ttyp vt in
      let cinfo = fenv#get_comp ckey in
      (* The memory reference must be the one of the parameter's memory
         address (register_formal): same base, pointed-to type, and null
         attribute; a different reference (e.g., with the pointer type
         itself) gives memory variables that are never read, and the field
         values read through the parameter (p->f) have no initial value. *)
      let tgttype =
        match ttyp with
        | TPtr (t, _) -> t
        | _ ->
           raise
             (CCHFailure
                (LBLOCK [
                     STR "mk_struct_par_deref: not a pointer type: ";
                     typ_to_pretty ttyp])) in
      let nullattr =
        if self#get_functionname = "main" then NotNull else CanBeNull in
      List.map (fun field ->
          let fuse = (field.fname,ckey) in
          let offset = Field (fuse,NoOffset) in
          let memref =
            vmgr#memrefmgr#mk_external_reference ~nullattr vInit tgttype in
          let chifmemvar = self#mk_memory_variable memref#index offset vt in
          let memvarInit = self#mk_initial_value chifmemvar field.ftype vt in
          (chifmemvar, memvarInit)) cinfo.cfields
    with
    | Invalid_argument s ->
       begin
         ch_error_log#add
           "struct not found"
           (LBLOCK [
                STR self#get_functionname;
                STR ": ";
                STR vinfo.vname;
                STR ": ";
                typ_to_pretty ttyp;
                STR ": ";
                STR s]);
         raise (CCHFailure (LBLOCK [STR self#get_functionname; STR ": "; STR s]))
       end

  method mk_check_variable
           (l:(bool * int * int) list) (vtyp:typ) (vtype:variable_type_t) =
    let cVal = vmgr#mk_check_variable l vtyp in
    self#add_chifvar cVal vtype

  method mk_external_state_variable (name: string) (vt: variable_type_t) =
    let cvar = vmgr#mk_external_state_variable name in
    self#add_chifvar cvar vt

  method mk_augmentation_variable
           (name:string) (purpose:string) (index:int) (vt:variable_type_t) =
    let cVal = vmgr#mk_augmentation_variable name purpose index in
    self#add_chifvar cVal vt

  method mk_call_var (name:string) (index:int) =
    self#mk_augmentation_variable name "call" index SYM_VAR_TYPE

  method private mk_fn_entry_call_var =
    self#mk_call_var "$fn-entry$" (-1)

  method get_fn_entry_call_var = self#mk_fn_entry_call_var

  method get_errno_write_var (context:program_context_int) =
    let ictxt = ccontexts#index_context context in
    let v = self#mk_augmentation_variable "$errno_written$" "errno_write" (ictxt) SYM_VAR_TYPE in
    H.add errno_write_variables v#getIndex v;
    v

  method mk_call_vars =
    let directcallsites =
      proof_scaffolding#get_direct_callsites self#get_functionname in
    begin
      List.iter (fun dc ->
          let vinfo = dc#get_callee in
          let args = dc#get_arguments in
          let context = dc#get_context in
          let location = dc#get_location in
          let returntype =
            match fenv#get_type_unrolled vinfo.vtype with
            | TFun (ty, _, _, _) -> ty
            | _ ->
               raise
                 (CCHFailure
                    (LBLOCK [
                         STR "Unexpected type for function: ";
                         STR vinfo.vname;
                         STR "; ";
                         typ_to_pretty vinfo.vtype])) in
          let fnxargs = List.map (fun _ -> None) args in
          let (_, septrvars) =
            List.fold_left (fun (counter,acc) arg ->
                TR.tfold
                  ~ok:(fun t ->
                    match t with
                    | TPtr (((TPtr _) as ty),_) ->
                       let sevar =
                         self#mk_function_sideeffect_value
                           location context vinfo fnxargs counter ty in
                       (counter + 1, sevar :: acc)
                    | _ -> (counter + 1, acc))
                  ~error:(fun err ->
                    begin
                      log_error_result
                        ~tag:"mk_call_vars"
                        ~msg:self#get_functionname
                        __FILE__ __LINE__
                        [String.concat ", " err];
                      (counter + 1, acc)
                    end)
                  (TR.tmap fenv#get_type_unrolled (type_of_exp self#get_fdecls arg)))
              (1,[]) args in
          let ptrvars =
            match returntype with
            | TPtr _ ->
               let fnrvar =
                 self#mk_function_return_value location context vinfo fnxargs in
               fnrvar :: septrvars
            | _ -> septrvars in
          let callname = vinfo.vname ^ "@" ^ (string_of_int location.line) in
          let callvars =
            List.map (fun v ->
                self#mk_call_var callname v#getName#getSeqNumber) ptrvars in
          let _ =
            chlog#add
              "call variables"
              (LBLOCK [
                   STR self#get_functionname; STR ": ";
                   pretty_print_list callvars (fun v -> v#toPretty) "[" "," "]"]) in
          H.add
            callvariables
            (ccontexts#index_context context) callvars) directcallsites;
      (*  TODO: add indirect callsite *)
      self#mk_fn_entry_call_var
    end

  method get_site_call_vars (context:program_context_int) =
    let ictxt = ccontexts#index_context context in
    let sitevars =
      if H.mem callvariables ictxt then H.find callvariables ictxt else [] in
    let xsitevars =
      H.fold (fun k v acc -> if k = ictxt then acc else v @ acc) callvariables [] in
    let xsitevars = self#mk_fn_entry_call_var :: xsitevars in
    (sitevars,xsitevars)

  method get_call_vars =
    let callvars = H.fold (fun _ v acc -> v @ acc) callvariables [] in
    self#mk_fn_entry_call_var :: callvars

  method get_errno_write_vars =
    H.to_seq_values errno_write_variables |> List.of_seq

  (* locations assigned a conditional post-initialized symbol:
     (location variable, symbol, prior-state variable), in translation
     order; unique per (variable, symbol) *)
  val mutable conditional_outparams: (variable_t * symbol_t * variable_t) list = []

  method register_conditional_outparam
           (v: variable_t) (sym: symbol_t) (prior: variable_t) =
    if List.exists (fun (v', s', _) ->
           v'#equal v && s'#getBaseName = sym#getBaseName
           && s'#getAttributes = sym#getAttributes) conditional_outparams then
      ()
    else
      conditional_outparams <- conditional_outparams @ [(v, sym, prior)]

  method get_conditional_outparams = conditional_outparams

  method mk_initial_value (v:variable_t) (t:typ) (vt:variable_type_t) =
    let aVal = vmgr#mk_initial_value v t in
    self#add_chifvar aVal vt

  method mk_stack_address_value (vinfo:varinfo) (offset:offset) (_t:typ) =
    let lvar = vmgr#mk_local_variable vinfo NoOffset in
    let cvar = self#add_chifvar lvar NUM_VAR_TYPE in
    let memref = vmgr#memrefmgr#mk_stack_reference cvar vinfo.vtype in
    let addrvar = vmgr#mk_memory_address memref#index offset in
    self#add_chifvar addrvar NUM_VAR_TYPE

  method mk_stack_memory_variable
           (vinfo:varinfo) (offset:offset) (_t:typ) (vt:variable_type_t) =
    let lvar = vmgr#mk_local_variable vinfo NoOffset in
    let cvar = self#add_chifvar lvar vt in
    let memref = vmgr#memrefmgr#mk_stack_reference cvar vinfo.vtype in
    self#mk_memory_variable memref#index offset vt

  method mk_global_address_value (vinfo:varinfo) (offset:offset) (_t:typ) =
    let gvar = vmgr#mk_global_variable vinfo NoOffset in
    let cvar = self#add_chifvar gvar NUM_VAR_TYPE in
    let memref = vmgr#memrefmgr#mk_global_reference cvar vinfo.vtype in
    let addrvar = vmgr#mk_memory_address memref#index offset in
    self#add_chifvar addrvar NUM_VAR_TYPE

  method private get_basevar_attributes
                   (v: variable_t): (ref_attribute_t * null_attribute_t) traceresult =
    if self#is_initial_parameter_value v then
      let (vinfo, _offset) = self#get_initial_parameter_vinfo v in
      let vtype = fenv#get_type_unrolled vinfo.vtype in
      let typattrs = CCHTypesUtil.get_typ_attributes vtype in
      let _ =
        log_diagnostics_result
          ~msg:self#get_functionname
          ~tag:"get_basevar_attributes"
          __FILE__ __LINE__
          ["vinfo.vname: " ^ vinfo.vname;
           "vinfo.vtype: " ^ (p2s (typ_to_pretty vtype));
           "typ attrs: " ^ (String.concat " " (List.map attribute_to_string typattrs));
           "vinfo.vattr: "
           ^ (String.concat " " (List.map attribute_to_string vinfo.vattr))] in
      if has_const_attribute vtype || has_deref_const_attribute vtype then
        Ok (ImmutableRef, CanBeNull)
      else
        Ok (RawPointer, CanBeNull)
    else
      Error [(elocm __LINE__); "v: " ^ (p2s v#toPretty); "Not yet implemented"]

  method private mk_external_reference (v: variable_t) (t: typ): memory_reference_int =
    TR.tfold
      ~ok:(fun (_refattr, nullattr) ->
        vmgr#memrefmgr#mk_external_reference ~nullattr v t)
      ~error: (fun e ->
        begin
          log_diagnostics_result
            ~msg:self#get_functionname
            ~tag:"mk_external_reference:attrs"
            __FILE__ __LINE__
            (e @ ["v: " ^ (p2s v#toPretty)]);
          vmgr#memrefmgr#mk_external_reference v t
        end)
    (self#get_basevar_attributes v)

  method mk_base_address_memory_variable_init
           (v: variable_t) (offset:offset) (t:typ) (vt: variable_type_t) =
    let memref = self#mk_external_reference v t in
    let chifmemvar = self#mk_memory_variable memref#index offset vt in
    let chifmemvarinit = self#mk_initial_value chifmemvar t vt in
    let _ =
      log_diagnostics_result
        ~tag:"mk_base_address_variable_init"
        ~msg:v#getName#getBaseName
        __FILE__ __LINE__
        ["offset: " ^ (p2s (offset_to_pretty offset));
         "type: " ^ (p2s (typ_to_pretty t));
         "chifmemvar: " ^ (p2s chifmemvar#toPretty)] in
    (chifmemvar, chifmemvarinit)

  method mk_base_address_memory_variable
           (v: variable_t) (offset:offset) (t:typ) (vt: variable_type_t) =
    let memref = self#mk_external_reference v t in
    let chifmemvar = self#mk_memory_variable memref#index offset vt in
    let _ =
      log_diagnostics_result
        ~tag:"mk_base_address_variable"
        ~msg:self#get_functionname
        __FILE__ __LINE__
        ["v: " ^ (p2s v#toPretty);
         "offset: " ^ (p2s (offset_to_pretty offset));
         "type: " ^ (p2s (typ_to_pretty t));
         "vt: " ^ (p2s (variable_type_to_pretty vt));
         "memref: " ^ (p2s memref#toPretty)
         ^ " (index: " ^ (string_of_int memref#index) ^ ")";
         "chifmemvar: " ^ (p2s chifmemvar#toPretty)] in
    chifmemvar

  method mk_global_memory_variable
           (vinfo:varinfo) (offset:offset) (_t:typ) (vt:variable_type_t) =
    let gvar = vmgr#mk_global_variable vinfo NoOffset in
    let cvar = self#add_chifvar gvar vt in
    let memref = vmgr#memrefmgr#mk_global_reference cvar vinfo.vtype in
    self#mk_memory_variable memref#index offset vt

  method mk_memory_address_value (memrefindex:int) (offset:offset) =
    let addrvar = vmgr#mk_memory_address memrefindex offset in
    self#add_chifvar addrvar NUM_VAR_TYPE

  method mk_string_address (s:string) (offset:offset) (t:typ) =
    let cvar = vmgr#mk_string_address s offset t in
    self#add_chifvar cvar NUM_VAR_TYPE

  method mk_function_return_value
           (loc:location)
           (pctxt:program_context_int)
           (callee:varinfo)
           (args:xpr_t option list) =
    let rvar = vmgr#mk_function_return_value loc pctxt callee args in
    self#add_chifvar rvar NUM_VAR_TYPE

  method mk_function_sideeffect_value
           (loc:location)
           (pctxt:program_context_int)
           (callee:varinfo)
           (args:xpr_t option list)
           (argindex:int) (argtype:typ) =
    let sevar =
      vmgr#mk_function_sideeffect_value loc pctxt callee args argindex argtype in
    self#add_chifvar sevar NUM_VAR_TYPE

  method mk_tainted_value
           (v:variable_t) (xopt1:xpr_t option) (xopt2:xpr_t option) (t:typ) =
    let tvar = vmgr#mk_tainted_value v xopt1 xopt2 t in
    self#add_chifvar tvar NUM_VAR_TYPE

  method mk_byte_sequence (v:variable_t) (xoptlen:xpr_t option) =
    let cvar = vmgr#mk_byte_sequence v xoptlen in
    self#add_chifvar cvar NUM_VAR_TYPE

  method mk_exp_return_value
           (loc:location)
           (pctxt:program_context_int)
           (callee:xpr_t)
           (args:xpr_t option list)
           (t:typ) =
    let rvar = vmgr#mk_exp_return_value loc pctxt callee args t in
    self#add_chifvar rvar NUM_VAR_TYPE

  (* An address-taken formal is read and written through its stack memory
     variable (mk_program_var, translate_lval); the memory variable is also
     initialized with the initial value (C11 6.9.1p9), next to the local
     variable. *)
  (* the initial-value variable of a scalar (non-pointer, non-aggregate)
     formal, as created by register_formal (unrolled type); None for
     pointers (whose entry value is a memory address) and aggregates *)
  method get_scalar_formal_initial_value
           (vinfo: varinfo) (vt: variable_type_t): variable_t option =
    match file_environment#get_type_unrolled vinfo.vtype with
    | TPtr _ | TComp _ | TArray _ | TFun _ | TVoid _ | TBuiltin_va_list _ -> None
    | t ->
       let cVar = vmgr#mk_local_variable vinfo NoOffset in
       let chifvar = self#add_chifvar cVar vt in
       Some (self#mk_initial_value chifvar t vt)

  method private register_formal (vinfo:varinfo) (vt:variable_type_t) =
    let with_memvar offset t ((name, ty, _chifvar, vInit) as entry) =
      if vinfo.vaddrof then
        [entry; (name, ty, self#mk_stack_memory_variable vinfo offset t vt, vInit)]
      else
        [entry] in
    match file_environment#get_type_unrolled vinfo.vtype with
    | TComp (ckey,_) ->
       let cinfo = file_environment#get_comp ckey in
       List.concat_map (fun f ->
           let offset = Field ((f.fname,f.fckey),NoOffset) in
           let cVar = vmgr#mk_local_variable vinfo offset in
           let chifvar = self#add_chifvar cVar vt in
           let vInit = self#mk_initial_value chifvar f.ftype vt in
           with_memvar offset f.ftype
             (cVar#get_name, f.ftype, chifvar, vInit)) cinfo.cfields
    | t ->
       let cVar = vmgr#mk_local_variable vinfo NoOffset  in
       let chifvar = self#add_chifvar cVar vt in
       let vInit = self#mk_initial_value chifvar t vt in
       let vInit =
         match t with
         | TPtr (tgttype, _) ->
            let nullattr =
              if self#get_functionname = "main" then NotNull else CanBeNull in
            let refattr =
              if self#get_functionname = "main" then MutableRef else RawPointer in
            let memref =
              vmgr#memrefmgr#mk_external_reference ~nullattr vInit tgttype in
            let memaddr = vmgr#mk_memory_address ~refattr memref#index NoOffset in
            self#add_chifvar memaddr vt
         | _ ->
            vInit in
       (* let chifvInit = self#add_chifvar vInit vt in *)
       with_memvar NoOffset t (vinfo.vname, t, chifvar, vInit)

  method register_formals (formals: varinfo list) (vt:variable_type_t) =
    List.concat (List.map (fun v -> self#register_formal v vt) formals)

  (* An address-taken global is read and written through its global memory
     variable; the memory variable is also initialized with the initial
     value at function entry. *)
  method private register_global (vinfo:varinfo) (vt:variable_type_t) =
    let with_memvar offset t ((name, ty, _chifvar, vInit) as entry) =
      if vinfo.vaddrof then
        [entry;
         (name, ty, self#mk_global_memory_variable vinfo offset t vt, vInit)]
      else
        [entry] in
    match file_environment#get_type_unrolled vinfo.vtype with
    | TComp (ckey,_) ->
       let cinfo = file_environment#get_comp ckey in
       List.concat_map (fun f ->
           let offset  = Field ((f.fname,f.fckey),NoOffset) in
           let cVar = vmgr#mk_local_variable vinfo offset in
           let chifvar = self#add_chifvar cVar vt in
           let vInit = self#mk_initial_value chifvar f.ftype vt in
           with_memvar offset f.ftype
             (cVar#get_name, f.ftype, chifvar, vInit)) cinfo.cfields
    | t ->
       let cVar = vmgr#mk_global_variable vinfo NoOffset in
       let chifvar = self#add_chifvar cVar vt in
       let vInit = self#mk_initial_value chifvar vinfo.vtype vt in
       with_memvar NoOffset t (vinfo.vname, t, chifvar, vInit)

  method register_globals (globals:varinfo list) (vt:variable_type_t) =
    List.concat (List.map (fun v -> self#register_global v vt) globals)

  method register_program_locals (locals:varinfo list) (vt:variable_type_t) =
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
    let rec register_fields v baseoffset comp =
      List.iter (fun f ->
             let foffset = Field ((f.fname,f.fckey),NoOffset) in
             let offset = compose_offset baseoffset foffset in
             begin
               ignore (self#mk_program_var v offset vt);
               match fenv#get_type_unrolled f.ftype  with
               | TComp (ckey,_) ->
                  let comp = fenv#get_comp ckey  in
                  register_fields v offset comp
               | _ -> ()
             end) comp.cfields in
    List.iter (fun v  ->
        begin
          ignore (self#mk_program_var v NoOffset vt);
          match fenv#get_type_unrolled v.vtype with
          | TComp (ckey,_) ->
             let comp = fenv#get_comp ckey in
             register_fields v NoOffset comp
          | _ -> ()
        end) locals

  method private get_variables_filtered f =
    let result = ref [] in
    let _ = H.iter (fun k v -> if f k then result := v :: !result) chifvars in
    !result

  method get_memory_variables =
    self#get_variables_filtered vmgr#is_memory_variable

  method get_memory_variables_with_base (v:variable_t) =
    let memvars = self#get_memory_variables in
    if self#is_memory_address v || self#is_memory_variable v then
      let memref = self#get_memory_reference v in
      List.filter (fun mv ->
          memref#index = (self#get_memory_reference mv)#index) memvars
    else
      memvars

  method get_variables_with_same_base (v:variable_t) =
    (* false only if the locations at offsets o1 and o2 from the same base
       are disjoint: different fields of the same struct (C11 6.7.2.1p15;
       not a union). The non-constant index of the written lval is assumed
       to be in bounds: an out-of-bounds access is undefined behavior and
       has its own proof obligation. Anything else may overlap, including
       different constant indices (the same base may be accessed with
       different types). *)
    let rec may_overlap (o1: offset) (o2: offset) =
      match (o1, o2) with
      | (Field ((f1, k1), r1), Field ((f2, k2), r2)) when k1 = k2 ->
         if f1 = f2 then
           may_overlap r1 r2
         else
           (try not (fenv#get_comp k1).cstruct with _ -> true)
      | (Index (e1, r1), Index (e2, r2))
           when e1 = e2 && is_constant_offset (Index (e1, NoOffset)) ->
         may_overlap r1 r2
      | _ -> true in
    let same_vinfo
          (isvar: variable_t -> bool)
          (getvar: variable_t -> (varinfo * offset)) =
      let (vinfo, voffset) = getvar v in
      List.filter (fun pv ->
          isvar pv
          && (let (pvinfo, pvoffset) = getvar pv in
              pvinfo.vid = vinfo.vid && may_overlap voffset pvoffset))
        (self#get_variables_filtered vmgr#is_program_variable) in
    if self#is_memory_variable v then
      let (_, voffset) = self#get_memory_variable v in
      List.filter (fun mv ->
          let (_, mvoffset) = self#get_memory_variable mv in
          may_overlap voffset mvoffset)
        (self#get_memory_variables_with_base v)
    else if self#is_memory_address v then
      self#get_memory_variables_with_base v
    else if self#is_local_variable v then
      (same_vinfo self#is_local_variable self#get_local_variable)
      @ self#get_memory_variables
    else if self#is_global_variable v then
      (same_vinfo self#is_global_variable self#get_global_variable)
      @ self#get_memory_variables
    else
      self#get_memory_variables

  method get_alias_variables ?(lvaltype: typ option) (v: variable_t) =
    let strict = CCHSettings.system_settings#strict_aliasing in
    (* the object a location belongs to *)
    let region (x: variable_t) =
      if self#is_memory_variable x then
        let (memref, offset) = self#get_memory_variable x in
        match memref#get_base with
        | CBaseVar (bv, _) ->
           Some (`External (Some bv#getName#getSeqNumber), Some memref#index, offset)
        | CUninterpreted _ -> Some (`External None, Some memref#index, offset)
        | CGlobalAddress gv ->
           let (vinfo, _) = self#get_global_variable gv in
           Some (`Global vinfo, Some memref#index, offset)
        | CStackAddress lv ->
           let (vinfo, _) = self#get_local_variable lv in
           Some (`Local vinfo, Some memref#index, offset)
        | CNull _ | CStringLiteral _ -> None
      else if self#is_global_variable x then
        let (vinfo, offset) = self#get_global_variable x in
        Some (`Global vinfo, None, offset)
      else if self#is_local_variable x then
        let (vinfo, offset) = self#get_local_variable x in
        Some (`Local vinfo, None, offset)
      else
        None in
    let addressable (r: [> `External of int option | `Global of varinfo | `Local of varinfo ]) =
      match r with
      | `External _ -> true
      | `Global vinfo -> vinfo.vaddrof || vinfo.vstorage <> Static
      | `Local vinfo -> List.mem vinfo.vid escaped_locals
      | _ -> false in
    let same_object r1 r2 =
      match (r1, r2) with
      | (`External (Some b1), `External (Some b2)) -> b1 = b2
      | (`Global v1, `Global v2) | (`Local v1, `Local v2) -> v1.vid = v2.vid
      | _ -> false in
    let vartype (x: variable_t) =
      try Some (self#get_variable_type x) with _ -> None in
    let types_alias x y =
      let tx = match lvaltype with Some t -> Some t | None -> vartype x in
      match (tx, vartype y) with
      | (Some t1, Some t2) -> types_may_alias ~strict t1 t2
      | _ -> true in
    match (try region v with _ -> None) with
    | None -> []
    | Some (r, mr, off) ->
       let candidates =
         self#get_variables_filtered (fun k ->
             (vmgr#is_memory_variable k
              || ((vmgr#is_global_variable k || vmgr#is_local_variable k)
                  && not (vmgr#is_check_variable k)))
             && k <> self#get_seqnr v) in
       List.filter (fun x ->
           match (try region x with _ -> None) with
           | None -> false
           | Some (rx, mrx, offx) ->
              if same_object r rx && mr = mrx then
                (* same object, same view: union members and non-constant
                   indices; distinct struct members do not overlap. A
                   variable for an aggregate that contains the written
                   location (a strict prefix of its offset) is not changed:
                   a store to a member leaves the other bytes of the
                   aggregate as they are (the padding bytes, C11 6.2.6.1p6,
                   are accounted for by the initialized-range checker). A
                   write to an aggregate does change its parts. *)
                member_offsets_overlap off offx
                && not (is_strict_offset_prefix offx off
                        && (match vartype x with
                            | Some t ->
                               (match fenv#get_type_unrolled t with
                                | TComp _ | TArray _ -> true
                                | _ -> false)
                            | None -> false))
              else if same_object r rx then
                (* same object, different view (a memory reference of a
                   different type, a cast) *)
                types_alias v x
              else
                (match (r, rx) with
                 | (`External _, _) -> addressable rx
                 | (_, `External _) -> addressable r
                 | _ -> false)
                && types_alias v x) candidates

  method get_unknown_write_variables =
    let addressable_program_variable (k: int) =
      (not (vmgr#is_check_variable k))
      && (if vmgr#is_global_variable k then
            let (vinfo, _) = vmgr#get_global_variable k in
            vinfo.vaddrof || vinfo.vstorage <> Static
          else if vmgr#is_local_variable k then
            let (vinfo, _) = vmgr#get_local_variable k in
            List.mem vinfo.vid escaped_locals
          else
            false) in
    self#get_variables_filtered (fun k ->
        vmgr#is_memory_variable k
        || (try addressable_program_variable k with _ -> false))

  method get_global_state_variables =
    let globalvars =
      List.map (fun v ->
          let (vinfo, _) = self#get_global_variable v in (vinfo.vname, v))
        (self#get_variables_filtered vmgr#is_global_variable) in
    let globalmemvars =
      List.fold_left (fun acc mv ->
          let memref = self#get_memory_reference mv in
          match memref#get_base with
          | CGlobalAddress gv when self#is_global_variable gv ->
             let (vinfo, _) = self#get_global_variable gv in
             (vinfo.vname, mv) :: acc
          | _ -> acc) [] self#get_memory_variables in
    globalvars @ globalmemvars

  method get_escaped_locals = escaped_locals

  method get_call_frame_variables =
    let is_escaped (v: variable_t) =
      let (vinfo, _) = self#get_local_variable v in
      List.mem vinfo.vid escaped_locals in
    let escapedlocalvars =
      List.filter is_escaped
        (self#get_variables_filtered vmgr#is_local_variable) in
    let memvars =
      List.filter (fun mv ->
          match (self#get_memory_reference mv)#get_base with
          | CBaseVar _ | CUninterpreted _ -> true
          | CStackAddress v -> is_escaped v
          | CGlobalAddress _ | CNull _ | CStringLiteral _ -> false)
        self#get_memory_variables in
    escapedlocalvars @ memvars

  method get_parameters =
    self#get_variables_filtered vmgr#is_fixed_value

  (* The variable that holds the value of [vinfo] (at an offset). For an
     address-taken variable that is its memory variable (stack or global
     base): the translator reads and writes only that variable; the local or
     global variable is assigned only at function entry and its facts may be
     stale. *)
  method get_vinfo_offset (v:variable_t) (vinfo:varinfo) =
    (* The memory variable of an address-taken scalar has offset [0] (the
       whole object, offset NoOffset). For an address-taken array or struct
       the offset of the memory variable is the offset of the part of the
       object (e.g., [i] for element i); it is returned as is (the memory
       variable is based on the variable itself, so voffset is NoOffset).
       A memory variable is created only for an access whose type is
       consistent with the type of the object at that offset, so it denotes
       the whole element or field. *)
    let is_aggregate () =
      match fenv#get_type_unrolled vinfo.vtype with
      | TArray _ | TComp _ -> true
      | _ -> false in
    let is_whole_object (offset: offset) =
      match offset with
      | NoOffset -> true
      | Index (Const (CInt (i64, _, _)), NoOffset) ->
         Int64.equal i64 Int64.zero && not (is_aggregate ())
      | _ -> false in
    let memvar_offset (vvinfo: varinfo) (voffset: offset) (offset: offset) =
      if vvinfo.vid <> vinfo.vid then
        None
      else if is_whole_object offset then
        Some voffset
      else
        match voffset with
        | NoOffset when is_aggregate () -> Some offset
        | _ -> None in
    if self#is_local_variable v then
      let (vvinfo,offset) = self#get_local_variable v in
      if vvinfo.vid = vinfo.vid && not vinfo.vaddrof then
        Some offset
      else
        None
    else if self#is_global_variable v then
      let (vvinfo,offset) = self#get_global_variable v in
      if vvinfo.vid = vinfo.vid && not vinfo.vaddrof then
        Some offset
      else
        None
    else if self#is_memory_variable v then
      let (memref,offset) = self#get_memory_variable v in
      match memref#get_base with
      | CStackAddress stackvar when self#is_local_variable stackvar ->
         let (vvinfo,voffset) = self#get_local_variable stackvar in
         memvar_offset vvinfo voffset offset
      | CGlobalAddress gvar when self#is_global_variable gvar ->
         let (vvinfo, voffset) = self#get_global_variable gvar in
         memvar_offset vvinfo voffset offset
      | _ -> None
    else
      None

  (* memory region manager services ------------------------------------------- *)

  method get_region_name (index:int) =
    let rec aux i =
      let reg = memregmgr#get_memory_region i in
      let rec pr_offset o =
        match o with
        | NoOffset -> ""
        | Field ((fname,_),oo) -> "." ^ fname ^ (pr_offset oo)
        | Index (Const (CInt (i64,_,_)),oo) ->
           "[" ^ (Int64.to_string i64) ^ "]" ^ (pr_offset oo)
        | Index (_,oo) -> "[.]" ^ (pr_offset oo) in
      match reg#get_memory_base with
      | CNull (-1) -> "null"
      | CNull i ->  (aux i) ^ "#null"
      | CStringLiteral s -> ((string_of_int (String.length s)) ^ "-char string")
      | CStackAddress v ->
         if vmgr#is_local_variable v#getName#getSeqNumber then
           let (vinfo,offset) = vmgr#get_local_variable v#getName#getSeqNumber in
           "stack variable " ^ vinfo.vname ^ (pr_offset offset)
         else if self#is_memory_variable v then
           let (memref,offset) = self#get_memory_variable v in
           match memref#get_base with
           | CBaseVar (v, _) ->
              let (vinfo,voffset) =
                vmgr#get_local_variable v#getName#getSeqNumber in
              "stack variable "
              ^ vinfo.vname
              ^ (pr_offset voffset)
              ^ (pr_offset offset)
           | base ->
              raise
                (CCHFailure
                   (LBLOCK [
                        STR "unexpected base variable of stack address region: ";
                        v#toPretty;
                        memory_base_to_pretty base]))
         else
           raise
             (CCHFailure
                (LBLOCK [
                     STR "stack address region of non-local-variable: ";
                     v#toPretty]))
      | CGlobalAddress v ->
         if vmgr#is_global_variable v#getName#getSeqNumber then
           let (vinfo, offset) = vmgr#get_global_variable v#getName#getSeqNumber in
           "global variable " ^ vinfo.vname ^ (pr_offset offset)
         else
           raise
             (CCHFailure
                (LBLOCK [
                     STR "global address region of non-global-variable: ";
                     v#toPretty]))
      | CBaseVar (v, _) -> "basevar " ^ v#getName#getBaseName
      | CUninterpreted s -> "unknown:" ^ s in
    aux index

  (* variable manager services ------------------------------------------------ *)

  method private get_seqnr (v:variable_t) = v#getName#getSeqNumber

  method get_variable_type (v:variable_t) =
    let seqnr = self#get_seqnr v in
    if seqnr >= 0 then
      vmgr#get_variable_type seqnr
    else
      raise
        (CCHFailure (LBLOCK [STR "Cannot determine type of temp variable"]))

  method is_augmentation_variable v =
    vmgr#is_augmentation_variable (self#get_seqnr v)

  method is_call_var v =
    self#is_augmentation_variable v
    && (vmgr#get_purpose  (self#get_seqnr v)) = "call"

  method is_errno_write_var v =
    self#is_augmentation_variable v
    && (vmgr#get_purpose (self#get_seqnr v)) = "errno_write"

  method get_indicator v = vmgr#get_indicator (self#get_seqnr v)

  method get_parameter_exp v = vmgr#get_parameter_exp (self#get_seqnr v)

  method get_global_exp v = vmgr#get_global_exp (self#get_seqnr v)

  method get_callvar_callee v =  vmgr#get_callee (self#get_seqnr v)

  method get_callsym_callee s  = vmgr#get_callee s#getSeqNumber

  method get_callvar_args v = vmgr#get_callee_args (self#get_seqnr v)

  method get_callsym_args s = vmgr#get_callee_args s#getSeqNumber

  method get_callvar_context v = vmgr#get_callee_context (self#get_seqnr v)

  method get_callsym_context s = vmgr#get_callee_context s#getSeqNumber

  method get_callsym_location s = vmgr#get_callee_location s#getSeqNumber

  method get_tainted_value_origin v =
    vmgr#get_tainted_value_origin (self#get_seqnr v)

  method get_tainted_value_bounds v =
    vmgr#get_tainted_value_bounds (self#get_seqnr v)

  method get_byte_sequence_origin v =
    vmgr#get_byte_sequence_origin (self#get_seqnr v)

  method get_memory_reference v = vmgr#get_memory_reference (self#get_seqnr v)

  method get_memory_region s = vmgr#memregmgr#get_memory_region s#getSeqNumber

  method is_program_variable v = vmgr#is_program_variable (self#get_seqnr v)

  method is_local_variable v = vmgr#is_local_variable (self#get_seqnr v)

  method is_global_variable v = vmgr#is_global_variable (self#get_seqnr v)

  method get_local_variable v = vmgr#get_local_variable (self#get_seqnr v)

  method get_global_variable v = vmgr#get_global_variable (self#get_seqnr v)

  method get_memory_variable v = vmgr#get_memory_variable (self#get_seqnr v)

  method get_memory_address v = vmgr#get_memory_address (self#get_seqnr v)

  method is_fixed_value v = vmgr#is_fixed_value (self#get_seqnr v)

  method is_initial_value v = vmgr#is_initial_value (self#get_seqnr v)

  method is_initial_parameter_value v =
    vmgr#is_initial_parameter_value (self#get_seqnr v)

  method get_initial_parameter_vinfo (v:variable_t): varinfo * offset =
    vmgr#get_initial_parameter_vinfo (self#get_seqnr v)

  method is_initial_parameter_deref_value v =
    vmgr#is_initial_parameter_deref_value (self#get_seqnr v)

  method is_initial_global_value v =
    vmgr#is_initial_global_value (self#get_seqnr v)

  method get_initial_value_variable v =
    vmgr#get_initial_value_variable (self#get_seqnr v)

  method is_function_return_value v =
    vmgr#is_function_return_value (self#get_seqnr v)

  method is_function_return_value_sym s =
    vmgr#is_function_return_value s#getSeqNumber

  method is_function_sideeffect_value v =
    vmgr#is_function_sideeffect_value (self#get_seqnr v)

  method is_function_sideeffect_value_sym s =
    vmgr#is_function_sideeffect_value s#getSeqNumber

  method is_tainted_value v = vmgr#is_tainted_value (self#get_seqnr v)

  method is_byte_sequence v = vmgr#is_byte_sequence (self#get_seqnr v)

  method has_constant_offset v = vmgr#has_constant_offset (self#get_seqnr v)

  method is_memory_address v = vmgr#is_memory_address (self#get_seqnr v)

  method is_mut_memory_address v = vmgr#is_mut_memory_address (self#get_seqnr v)

  method is_ref_memory_address v = vmgr#is_ref_memory_address (self#get_seqnr v)

  method get_memory_address_wrapped_value v =
    vmgr#get_memory_address_wrapped_value (self#get_seqnr v)

  method is_string_literal_address v =
    vmgr#is_string_literal_address (self#get_seqnr v)

  method get_string_literal_address_string (v: variable_t) =
    vmgr#get_string_literal_address_string (self#get_seqnr v)

  method is_memory_variable v = vmgr#is_memory_variable (self#get_seqnr v)

  method check_variable_applies_to_po
           (v:variable_t) ?(argindex=(-1)) (isppo:bool) (po_id:int) =
    vmgr#applies_to_po (self#get_seqnr v) ~argindex isppo po_id

  method is_errno_temp (v:int) =
    List.mem v errno_temps

  method is_fixed_xpr (x:xpr_t) =
    match x with
    | XVar v -> self#is_fixed_value v
    | XConst _ -> true
    | XOp (_,l) -> List.for_all self#is_fixed_xpr l
    | XAttr (_,x) -> self#is_fixed_xpr x

  method get_declared_type_value_range (v:variable_t) =
    if self#is_local_variable v || self#is_global_variable v then
      let (vinfo,offset) =
        if self#is_local_variable v then
          self#get_local_variable v
        else
          self#get_global_variable v in
      match offset with
      | NoOffset ->
         let ty = vinfo.vtype in
         let typerange = range_of_type self#get_fdecls ty in
         (Some typerange#min, Some typerange#max)
      | _ -> (None,None)
    else
      (None,None)

  (* transactions and requests for transaction variables ---------------------   *)

  val mutable tmps_requested = 0
  val mutable in_transaction = false
  val mutable constant_table = new NumericalCollections.table_t

  method private within_transaction = in_transaction

  method start_transaction =
    if in_transaction then
      raise
        (CCHFailure (STR "Attempt to start transaction while within transaction"))
    else
      begin
	tmps_requested <- 0;
	scope#startTransaction;
	in_transaction <- true
      end

  method end_transaction =
    let constant_assignments =
      constant_table#fold (fun a num tmp -> (ASSIGN_NUM (tmp, NUM num)) :: a) [] in
    begin
      scope#endTransaction;
      in_transaction <- false;
      constant_table <- new NumericalCollections.table_t;
      (tmps_requested > 0, List.rev constant_assignments)
    end

  method mk_num_temp =
    let v = scope#requestNumTmpVariable in
    begin tmps_requested <- tmps_requested + 1; v end

  method mk_sym_temp =
    let v = scope#requestSymTmpVariable in
    begin tmps_requested <- tmps_requested + 1; v end

  method mk_temp (t:variable_type_t):variable_t =
    if self#within_transaction then
      if is_numerical_type t then self#mk_num_temp else self#mk_sym_temp
    else
      let _ = self#start_transaction in
      let tmp =
        if is_numerical_type t then self#mk_num_temp else self#mk_sym_temp in
      let _ = self#end_transaction in
      tmp

  method private get_temp (vt:variable_type_t):variable_t =
    if self#within_transaction then
      self#mk_temp vt
    else
      let _ = self#start_transaction in
      let tmp = self#mk_temp vt in
      let _ = self#end_transaction in
      tmp

  method private enter_constant (constant:numerical_t) =
    let tmp = self#mk_num_temp in begin constant_table#set constant tmp; tmp end

  method mk_num_constant (constant:numerical_t) =
    match constant_table#get constant with
    | Some v -> v
    | _ -> self#enter_constant constant

  (* breakout blocks  --------------------------------------------------------- *)

  val break_stack = new stack_t
  val loop_stack = new stack_t

  method get_function_break_label = "function_block"

  method private loop_block_name i = "loop_block_" ^ (string_of_int i)
  method private switch_block_name i = "switch_block_" ^ (string_of_int i)

  method private push_break =
    let top = try break_stack#top with CHFailure _ -> 0 in
    break_stack#push (top+1)

  method private pop_break = ignore (break_stack#pop)

  method get_break_label =
    if loop_stack#top then                  (* Break in loop *)
      let l = break_stack#listFromTop in
      let subtop =
	try
	  List.nth l 1
	with
	  Failure _ ->
	    begin
	      ch_error_log#add "invocation error"
		(STR "Cannot access subtop in getBreakLabel");
	      raise (CCHFailure (STR "environment#getBreakLabel"))
	    end in
      self#loop_block_name subtop
    else                                    (* Break in switch *)
      let top = break_stack#top in
      self#switch_block_name top

  method get_continue_label =
    let break_list = break_stack#listFromTop in
    let loop_list = loop_stack#listFromTop in
    let rec findlabel bl ll =
      match (bl,ll) with
	([],_ )
      | (_ ,[]) ->
	begin
	  ch_error_log#add
            "invocation error"
	    (STR "Unexpected request for ContinueLabel");
	  raise (CCHFailure (STR "environment#getContinueLabel"))
	end
      | (i::_,true::_) ->
	 self#loop_block_name i
      | ( _::bt, _::lt ) ->
	 findlabel bt lt in
    findlabel break_list loop_list

  method start_loop =
    begin
      self#push_break;
      self#push_break;
      loop_stack#push true
    end

  method end_loop =
    begin
      self#pop_break;
      self#pop_break;
      ignore(loop_stack#pop)
    end

  method start_switch =
    begin
      self#push_break;
      loop_stack#push false
    end

  method end_switch =
    begin
      self#pop_break;
      ignore (loop_stack#pop)
    end

end


let mk_c_environment = new c_environment_t
