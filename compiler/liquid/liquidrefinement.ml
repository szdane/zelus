(**********************************************************************
liquidrefinement.ml – prototype integration of the Zelus AST to 
                  Liquid Fixpoint translation to the compiler
---------------------------------------------------------------------
For each binding we
1. synthesise a singleton type for the rhs,
2. query LiqF to check the singleton ≤ refinement type,
3. if SAFE we extend  with `x : annotation`.

Usage with the test AST:
ocamlfind ocamlopt -I ../global -I ../parsing ../global/zlocation.ml ../parsing/zparsetree.ml pprint.ml gen.ml liquidrefinement.ml testliquid.ml -o example_
./example_

Usage with the compiler: change z3refinement.implementation_list to liquidrefinement.implementation_list
***********************************************************************)

open Zelus
open Typing
open Gen 

open Zident
open Global
open Modules
open Deftypes
open Ztypes
open Typerrors

open Zmisc
open Zlocation
open Format

open List
open Hashtbl
open Str 
open Lident

open Zparsetree

open Utilities
open ResetUtils

exception Predicate_derivative_error of Zlocation.location * string

(* Syntactic total derivative of a real-arithmetic predicate. [derivatives]
   explicitly maps each variable to its time derivative: it may contain fresh
   derivative symbols or the RHSs of the ODEs. Constant parameters must map to
   zero; an absent variable is an error, rather than an implicit constant.

   This is the differential-induction derivative, not differentiation of a
   Boolean-valued function. Non-strict comparisons and equality retain their
   relation; strict ones weaken to non-strict ((e > k)' = e' >= k', Platzer,
   Logical Foundations of Cyber-Physical Systems, 2018). Both AND and OR
   differentiate to AND. See also Definition 3.2 (3.2--3.3) of
   https://symbolaris.com/pub/diffcut.pdf. Negations are pushed into comparisons
   first. The initial fragment is polynomial real arithmetic; temporal
   operators, division, disequality and arbitrary calls are rejected.

   With [cofactor = g], comparisons are normalized to h >= 0, h > 0 or
   h = 0 and produce the Darboux premise h' >= g*h or h' = g*h. Strict
   inequalities also use >=. See Platzer and Tan, LICS 2018, Lemma 3.2:
   https://lfcps.org/pub/diffaxiomatic.pdf. The cofactor must be polynomial.

   This helper does not establish initial conditions, reset preservation or
   the evolution-domain implication needed for a complete typing rule. *)
let differentiate_predicate
    ?cofactor
    ~(derivatives : (Zparsetree.longname * Zparsetree.exp) list)
    (predicate : Zparsetree.exp) : Zparsetree.exp =
  let error e message =
    raise (Predicate_derivative_error (e.loc, message)) in
  let real loc n = { desc = Econst (Efloat n); loc } in
  let number n e =
    match e.desc with
    | Econst (Efloat f) -> f = n
    | Econst (Eint i) -> float_of_int i = n
    | _ -> false in
  let app loc op args =
    { desc = Eapp ({ app_inline = false; app_statefull = false },
                   { desc = Evar (Name op); loc }, args); loc } in
  let add loc a b =
    if number 0.0 a then b else if number 0.0 b then a
    else app loc "+." [a; b] in
  let mul loc a b =
    if number 0.0 a || number 0.0 b then real loc 0.0
    else if number 1.0 a then b else if number 1.0 b then a
    else app loc "*." [a; b] in
  let neg loc a =
    if number 0.0 a then real loc 0.0 else app loc "-." [real loc 0.0; a] in
  let sub loc a b =
    if number 0.0 b then a else if number 0.0 a then neg loc b
    else app loc "-." [a; b] in
  let operator f =
    match f.desc with
    | Evar (Name op) -> Some op
    | Evar (Modname { qual; id }) when qual = Initial.stdlib_module -> Some id
    | _ -> None in
  let rec term e =
    match e.desc with
    | Econst (Eint _ | Efloat _) -> e, real e.loc 0.0
    | Evar name ->
        (match List.assoc_opt name derivatives with
         | Some derivative -> e, derivative
         | None -> error e ("Missing time derivative for " ^ Pprint.string_of_longname name))
    | Etypeconstraint (inner, _) -> term inner
    | Eapp (_, f, args) ->
        (match operator f, args with
         | Some "", [a] -> term a (* Utilities.mk_paren *)
         | Some ("~+" | "~+."), [a] -> term a
         | Some ("~-" | "~-.") , [a] ->
             let a, da = term a in neg e.loc a, neg e.loc da
         | Some ("+" | "+."), [a; b] ->
             let a, da = term a and b, db = term b in
             app e.loc "+." [a; b], add e.loc da db
         | Some ("-" | "-."), [a; b] ->
             let a, da = term a and b, db = term b in
             app e.loc "-." [a; b], sub e.loc da db
         | Some ("*" | "*."), [a; b] ->
             let a, da = term a and b, db = term b in
             app e.loc "*." [a; b], add e.loc (mul e.loc da b) (mul e.loc a db)
         | _ -> error e "Unsupported arithmetic in predicate derivative (expected a polynomial)")
    | _ -> error e "Unsupported arithmetic in predicate derivative (expected a polynomial)"
  and formula negated e =
    match e.desc with
    | Econst (Ebool b) -> { e with desc = Econst (Ebool (b <> negated)) }
    | Etypeconstraint (inner, _) -> formula negated inner
    | Eapp (_, f, args) ->
        (match operator f, args with
         | Some "", [p] -> formula negated p
         | Some "not", [p] -> formula (not negated) p
         | Some ("&&" | "||"), [p; q] ->
             app e.loc "&&" [formula negated p; formula negated q]
         | Some ("=" | "<" | "<=" | ">" | ">=" as relation), [a; b] ->
             let relation =
               if not negated then relation
               else match relation with
                 | "<" -> ">=" | "<=" -> ">" | ">" -> "<=" | ">=" -> "<"
                 | _ -> error e "Disequality is not supported in predicate derivatives" in
             (* Strict comparisons differentiate to non-strict ones,
                (e > k)' = e' >= k' (Platzer, LFCPS 2018): e - k > 0
                initially and never decreasing stays positive. *)
             let relation = match relation with
               | "<" -> "<=" | ">" -> ">=" | r -> r in
             let a, da = term a and b, db = term b in
             (match cofactor with
              | None -> app e.loc relation [da; db]
              | Some g ->
                  let g, _ = term g in
                  let h, dh = match relation with
                    | "<=" -> sub e.loc b a, sub e.loc db da
                    | _ -> sub e.loc a b, sub e.loc da db in
                  app e.loc (if relation = "=" then "=" else ">=")
                    [dh; mul e.loc g h])
         | _ -> error e "Unsupported predicate derivative (expected comparisons and Boolean connectives)")
    | _ -> error e "Unsupported predicate derivative (expected comparisons and Boolean connectives)" in
  formula false predicate

(* Product syntax in the supplied invariant provides cofactor candidates,
   not assumptions. In [0 <= h && h*g >= 0], the second conjunct suggests g
   for the first one, but both conjuncts must still be established and proved.
   Match products up to association, operand order, unit factors and sign;
   do not divide by h (which can vanish) or invent rational cofactors. *)
let darboux_cofactors ~(polynomial : Zparsetree.exp)
    (invariant : Zparsetree.exp) : Zparsetree.exp list =
  let binary op a b = mk_app (mk_var op) [a; b] in
  let zero = {desc = Econst (Efloat 0.0); loc = dummy_loc} in
  let one = {desc = Econst (Efloat 1.0); loc = dummy_loc} in
  let number n e = match e.desc with
    | Econst (Efloat f) -> f = n
    | Econst (Eint i) -> float_of_int i = n
    | _ -> false in
  let rec factors e = match e.desc with
    | Etypeconstraint (p, _) -> factors p
    | Eapp (_, {desc = Evar (Name ("" | "~+" | "~+.")); _}, [p]) -> factors p
    | Eapp (_, {desc = Evar (Name ("~-" | "~-.")); _}, [p]) -> factors p
    | Eapp (_, {desc = Evar (Name ("-" | "-.")); _}, [a; b])
        when number 0.0 a -> factors b
    | Eapp (_, {desc = Evar (Name ("-" | "-.")); _}, [a; b])
        when number 0.0 b -> factors a
    | Eapp (_, {desc = Evar (Name ("*" | "*.")); _}, [a; b]) ->
        factors a @ factors b
    | _ when number 1.0 e || number (-1.0) e -> []
    | _ -> [e] in
  let key e = Pprint.string_of_expr e in
  let rec remove wanted available = match wanted with
    | [] -> Some available
    | h :: hs ->
        let rec take before = function
          | [] -> None
          | x :: xs when key h = key x -> remove hs (List.rev_append before xs)
          | x :: xs -> take (x :: before) xs in
        take [] available in
  let target = factors polynomial in
  let candidates = ref [] in
  let rec visit e =
    (match e.desc with
     | Eapp (_, {desc = Evar (Name ("*" | "*.")); _}, [_; _])
         when target <> [] ->
         (match remove target (factors e) with
          | Some remaining ->
              let g = List.fold_left (binary "*.") one remaining in
              candidates := g :: binary "-." zero g :: !candidates
          | None -> ())
     | _ -> ());
    match e.desc with
    | Eapp (_, _, args) -> List.iter visit args
    | Etypeconstraint (p, _) -> visit p
    | _ -> () in
  visit invariant;
  List.sort_uniq (fun a b -> String.compare (key a) (key b)) !candidates


(* new code for ** *)
let rec const_value_of_pred (p : Zparsetree.exp) : Zparsetree.exp option =
  match p.Zparsetree.desc with
  | Zparsetree.Eapp (_, { Zparsetree.desc = Zparsetree.Evar (Name "="); _ },
                     [ { Zparsetree.desc = Zparsetree.Evar (Name "v"); _ };
                       ({ Zparsetree.desc = Zparsetree.Econst _; _ } as c) ]) -> Some c
  | Zparsetree.Eapp (_, { Zparsetree.desc = Zparsetree.Evar (Name "&&"); _ }, [a; b]) ->
      (match const_value_of_pred a with
       | Some c -> Some c
       | None -> const_value_of_pred b)
  | Zparsetree.Eapp (_, { Zparsetree.desc = Zparsetree.Evar (Name ""); _ }, [inner]) ->
      const_value_of_pred inner
  | _ -> None

let int_of_const (c : Zparsetree.exp) : int option =
  match c.Zparsetree.desc with
  | Zparsetree.Econst (Eint n) -> Some n
  | Zparsetree.Econst (Efloat f) when Float.is_integer f -> Some (int_of_float f)
  | _ -> None

let exponent_value (ex : Zparsetree.exp) : int option =
  match ex.Zparsetree.desc with
  | Zparsetree.Evar (Name p) ->
      (match find_binding p with
       | Some { Zparsetree.desc = Zparsetree.Erefinement (_, pred); _ } ->
           Option.bind (const_value_of_pred pred) int_of_const
       | _ -> None)
  | _ -> int_of_const ex

let rec expand_pow (e : Zparsetree.exp) : Zparsetree.exp =
  match e.Zparsetree.desc with
  | Zparsetree.Eapp (_, { Zparsetree.desc = Zparsetree.Evar (Name "**"); _ }, [b; ex]) ->
      let b' = expand_pow b in
      (match exponent_value ex with
       | Some n when n >= 1 ->
           let rec prod k =
             if k = 1 then b' else mk_app (mk_var "*") [b'; prod (k - 1)]
           in
           mk_paren (prod n)
       | _ ->
           failwith "Liquid type error: '**' needs an exponent that is a literal \
                     or a constant variable with a known integer value >= 1")
  | Zparsetree.Eapp (ai, f, args) ->
      { e with Zparsetree.desc = Zparsetree.Eapp (ai, f, List.map expand_pow args) }
  | Zparsetree.Etuple es ->
      { e with Zparsetree.desc = Zparsetree.Etuple (List.map expand_pow es) }
  | _ -> e

let vc_gen_expression_orig = vc_gen_expression
let vc_gen_expression_shifted_orig = vc_gen_expression_shifted

let vc_gen_expression e =
  (expand_pow { Zparsetree.desc = vc_gen_expression_orig e; loc = dummy_loc }).Zparsetree.desc

let vc_gen_expression_shifted ~shift e =
  (expand_pow { Zparsetree.desc = vc_gen_expression_shifted_orig ~shift e; loc = dummy_loc }).Zparsetree.desc
  (* end new code *)

let build_fby_pred_with_ghosts ~(binder:string)
                               ~(base:string) rhs1 rhs2
  : Zparsetree.exp =
  (* create and add ghosts *)
  let g_e = gensym "hd" in
  let g_f = gensym "tl" in
  let ty_1 = add_bool_ghost g_e mk_true in
  let ty_2 = add_bool_ghost g_f mk_true in
  let e_var = mk_var g_e in
  let f_var = mk_var g_f in
  let hd_e  = t_hd "Bool" e_var in
  let xgm_f = t_X  "Bool" (t_G "Bool" (t_M "Bool" f_var)) in
  mk_and rhs2 (mk_and (mk_paren (mk_eq (mk_var g_f) (mk_paren rhs1))) xgm_f)


(* Memoised check that the external `fixpoint` binary is resolvable on PATH.
   Without this, a missing binary makes `Sys.command` return 127, which
   `fixpoint_is_safe` would otherwise report as a failed typecheck. *)
let fixpoint_available =
  lazy (Sys.command "command -v fixpoint > /dev/null 2>&1" = 0)

let ensure_fixpoint_installed () =
  if not (Lazy.force fixpoint_available) then
    failwith
      "fixpoint executable not found on PATH: the Liquid Fixpoint solver \
       is not installed. Install it (see https://github.com/ucsd-progsys/liquid-fixpoint) \
       and ensure `fixpoint` is on your PATH."

(* Where a query that did NOT check out is kept, so the failure can be replayed
   against the solver by hand instead of reconstructed from the error message:

     fixpoint liquid_failures/<Module>_001_<check>.fq

   Overridable with ZELUS_FQ_DUMP_DIR; the default is [./liquid_failures],
   i.e. relative to wherever `zeluc` was invoked. *)
let fq_dump_dir =
  lazy (
    match Sys.getenv_opt "ZELUS_FQ_DUMP_DIR" with
    | Some d when String.trim d <> "" -> d
    | _ -> Filename.concat (Sys.getcwd ()) "liquid_failures")

(* Numbers the dumps in the order the checks ran, which is also the order in
   which they are reported. *)
let fq_dump_count = ref 0

let sanitize_label (s : string) : string =
  let s = if String.trim s = "" then "check" else String.trim s in
  let s = if String.length s > 48 then String.sub s 0 48 else s in
  String.map
    (function ('A'..'Z' | 'a'..'z' | '0'..'9' | '-' | '.') as c -> c | _ -> '_')
    s

(* [Sys.mkdir] makes one level only, so a nested ZELUS_FQ_DUMP_DIR needs this. *)
let rec mkdir_p (dir : string) : unit =
  if not (Sys.file_exists dir) then begin
    let parent = Filename.dirname dir in
    if parent <> dir then mkdir_p parent;
    Sys.mkdir dir 0o755
  end

(* Write [fq_txt] where the user can re-run it, and return the path.

   The file is the query verbatim, preceded by `//` comments (which the fq
   parser accepts), so the saved file is directly replayable. Every failure of
   the dump itself is swallowed: this is a debugging aid, and an unwritable
   directory must not turn into a compile error on top of the type error that
   is the real news. *)
let save_failing_fq ~(label : string) (fq_txt : string) : string option =
  try
    let dir = Lazy.force fq_dump_dir in
    mkdir_p dir;
    incr fq_dump_count;
    (* The module name keeps the dumps of a whole-directory run (say the neg
       test suite, which shares one dump dir) from colliding on a check name
       as common as [x]. *)
    let md = sanitize_label Modules.current.name in
    let path =
      Filename.concat dir
        (Printf.sprintf "%s_%03d_%s.fq" md !fq_dump_count (sanitize_label label))
    in
    let oc = open_out path in
    Printf.fprintf oc
      "// UNSAFE liquid-refinement query\n\
       // module : %s\n\
       // check  : %s\n\
       // replay : fixpoint %s\n\n%s\n"
      Modules.current.name label (Filename.quote path) fq_txt;
    close_out oc;
    Some path
  with _ -> None

(* [label] names the check being run; it only ever reaches the dumped file name
   and the message that points at it. *)
(* Quiet queries try optional proof certificates. A rejected candidate is
   inconclusive; the final mandatory check still reports and saves failures. *)
(* Evaluation instrumentation (journal experiments). Purely observational:
   counters and timers only, reported when ZELUS_VERIFY_STATS names a file.
   Nothing here influences which queries are built or how they are decided. *)
module Stats = struct
  let solver_s = ref 0.0          (* wall time inside Sys.command "fixpoint" *)
  let queries = ref 0             (* mandatory queries sent to fixpoint *)
  let quiet_queries = ref 0       (* optional Darboux-candidate queries *)
  let quiet_accepted = ref 0
  let failed = ref 0
  let constraints = ref 0         (* "constraint:" blocks across all queries *)
  let darboux_atoms = ref 0       (* atoms discharged by a Darboux cofactor *)
  let di_atoms = ref 0            (* atoms discharged by plain differential induction *)
  let cut_checks = ref 0          (* flow checks that had earlier cuts available *)
  let guarded_segments = ref 0    (* segments whose flow/bridge LHS has domain facts *)
  let trivial (g : Zparsetree.exp) = match g.Zparsetree.desc with
    | Zparsetree.Econst (Ebool true) -> true | _ -> false
  let count_constraints txt =
    let re = Str.regexp "^constraint:" in
    let rec go i n = match Str.search_forward re txt i with
      | j -> go (j + 1) (n + 1) | exception Not_found -> n in
    go 0 0
end

let fixpoint_is_safe ?(label = "check") ?(quiet = false) (fq_txt : string) : bool =
  ensure_fixpoint_installed ();
(* debug (Printf.sprintf "%s" fq_txt); *)
(* new code display for name of variable rhs & lhs *)
  (* Printf.printf "\n\n\027[1;36m>>> [CHECKING] %s\027[0m%!" label;
  fq_txt
  |> String.split_on_char '\n'
  |> List.map String.trim
  |> List.filter (fun l ->
      let starts p =
        String.length l >= String.length p
        && String.sub l 0 (String.length p) = p
      in
      starts "lhs" || starts "rhs")
  |> List.iter debug; *)
  if not quiet then Printf.printf "\n\n\027[1;36m>>> [CHECKING] %s\027[0m\n%s\n%!"
  label fq_txt;
(* end new code *)
  let tmp_dir = Filename.get_temp_dir_name () in
  let tmp = Filename.temp_file ~temp_dir:tmp_dir "liq_query" ".fq" in
  let oc = open_out tmp in
  output_string oc fq_txt;
  close_out oc;
  (* let status = Sys.command (Printf.sprintf "fixpoint %s" (Filename.quote tmp)) in *)
  (* new code display *)
  let t0 = Unix.gettimeofday () in
  let status = Sys.command (Printf.sprintf "fixpoint %s%s" (Filename.quote tmp)
    (if quiet then " > /dev/null 2>&1" else "")) in
  let dt = Unix.gettimeofday () -. t0 in
  Stats.solver_s := !Stats.solver_s +. dt;
  if quiet then begin incr Stats.quiet_queries;
    if status = 0 then incr Stats.quiet_accepted end
  else begin incr Stats.queries; if status <> 0 then incr Stats.failed end;
  Stats.constraints := !Stats.constraints + Stats.count_constraints fq_txt;
  if not quiet then begin
    if status = 0 then begin
      let color = if dt > 10.0 then "\027[1;38;5;208m" else "\027[1;32m" in
      Printf.printf "%s>>> [DONE]  %s (%.2fs)\027[0m\n\n%!" color label dt
    end else
      Printf.printf "\027[1;31m>>> [FAILED] %s (%.2fs)\027[0m\n\n%!" label dt
  end;
(* end new code *)
  (try Sys.remove tmp with Sys_error _ -> ());
  if status <> 0 && not quiet then begin
    match save_failing_fq ~label fq_txt with
    | Some path ->
        Printf.printf
          "[liquid] failing query saved to %s\n         replay with: fixpoint %s\n%!"
          path (Filename.quote path)
    | None ->
        Printf.printf
          "[liquid] failing query for %s could not be saved (dump dir %s is not writable)\n%!"
          label (Lazy.force fq_dump_dir)
  end;
  status = 0

let rec contains_X (e:Zparsetree.exp) : bool =
  match e.desc with
  | Zparsetree.Eapp (_, { desc = Zparsetree.Evar (Name "nxt"); _ }, _args) -> true
  | Zparsetree.Eapp (_, _f, args) -> List.exists contains_X args
  | Zparsetree.Etuple es          -> List.exists contains_X es
  | _ -> false
  


(* v = e  &&  X(G(M(v = e))) — "tail" NF used for fby tails *)
(* let nf_eq_v_rhs_fby_tail (e:Zelus.exp) : Zparsetree.exp =
  let v_eq = mk_eq (mk_v ()) { desc = vc_gen_expression e; loc = dummy_loc } in
  mk_and v_eq (mk_X (mk_G ( v_eq))) *)


let mk_eq_v_to_zls (e_zls : Zelus.exp) name : Zparsetree.exp =
    (* let v = mk_v () in *)
    let name =  mk_var name in 
    let ez = { desc = vc_gen_expression e_zls; loc = dummy_loc } in
    mk_eq name ez

let nf_eq_v_rhs (rhs_zls:Zelus.exp) name : Zparsetree.exp =
  let v_eq = mk_eq_v_to_zls rhs_zls name in
  mk_and v_eq (mk_X (mk_G v_eq))


(* THE RESERVED VALUE VARIABLE.

   The .fq encoding pins two conventions that must agree:

   - environment facts: [Gen.bind_line_of_ty] emits [bind N <progvar> : {v:Base |
     P}], so a fact's predicate MUST be written over [v] (fixpoint substitutes
     v := progvar).
   - constraints: [run_subtyping_pred] emits [lhs {B:Base | P}] / [rhs {B:Base |
     Q}], so P and Q must be written over the same [B].

   A source annotation may name its binder anything ([{(vflow:int) | ...}]),
   while every synthesized predicate uses [mk_v ()] = [v]. Left unreconciled,
   the two meet in one query as [lhs {n:real | v = n}] — [v] free, [n] captured —
   which is unprovable no matter what the program does. So: every SOURCE-declared
   refinement is alpha-renamed to [v] on the way in, and [v] is the value
   variable everywhere downstream. The declared name survives only in messages. *)
let value_var = "v"

(* {(b:base) | P}  ->  P[b := v].  For SOURCE annotations only: predicates
   already in gamma are over [v] by the invariant above, and renaming those by
   their gamma binder (which [add_binding] sets to the program variable's own
   name) would rewrite the program variable instead of the value variable. *)
let canon_declared_pred ~(declared:string) (p:Zparsetree.exp) : Zparsetree.exp =
  if declared = value_var then p else rename_var_in_exp declared value_var p

(* Head of an application, when it names something that could be a user function
   whose refinement signature we are meant to look up.

   Arithmetic and comparison in Zelus are ORDINARY applications of a Stdlib
   value — [x + 6] is [Eapp (Eglobal (Modname {qual="Stdlib"; id="+"}), [x; 6])],
   not an [Eop] — and [Typing] (which runs before this pass) is what rewrites the
   parser's [Name "+"] into that [Modname]. Such heads have no [fun_sigs] entry
   and never will: fixpoint interprets [+ - * / >= = && ||] natively, so the
   predicate needs no signature. Returning [None] for them keeps them out of the
   call-checking rule.

   Non-operator callees still return [Some], so an unannotated/unknown function
   keeps producing an explicit error rather than being silently synthesized as an
   uninterpreted symbol that [Gen.to_fq] never declares a sort for.

   Caveat: unary [~-] / [~-.] are operator-like and so land in the default
   synthesis arm, but they are absent from [Pprint.is_infix] and would print as
   an uninterpreted application. Unary minus on a literal is folded by the parser,
   so this only bites on [~-. x]. *)
let applied_user_fun_name (fexp : Zelus.exp) : string option =
  match fexp.e_desc with
  | Zelus.Eglobal { lname = Name n }
  | Zelus.Eglobal { lname = Modname { id = n; _ } } ->
      if is_operator_like_name n then None else Some n
  | _ -> None

  (* Convert a Zelus predicate to ZPT expr for "now" and "next" parts.
     [binder] is the DECLARED binder of the source annotation; the result is
     always over [value_var] (see [canon_declared_pred]). *)
let zls_pred_to_nf ~(binder:string) (pred_zls:Zelus.exp) : Zparsetree.exp =
    let p =
      canon_declared_pred ~declared:binder
        { desc = vc_gen_expression pred_zls; loc = dummy_loc }
    in
    (* Top-only behavior for temporal heads; otherwise, append X true
       unless an X(...) already occurs somewhere inside p. *)
    match p.desc with
    | Zparsetree.Eapp (_, {desc = Zparsetree.Evar (Name "globally"); _}, [_]) ->
        (* e.g., G(phi)  ->  phi && X(G(phi)) *)
        let inner =
          match p.desc with
          | Zparsetree.Eapp (_, _, [q]) -> q
          | _ -> mk_true
        in
        mk_and inner (mk_X p)
  
    | Zparsetree.Eapp (_, {desc = Zparsetree.Evar (Name "nxt"); _}, [_]) ->  mk_and (mk_true) p
    | Zparsetree.Eapp (_, {desc = Zparsetree.Evar (Name "m"); _}, [_]) ->
        (* already X(...) or M(...):  true && X(original) *)
        mk_and (mk_true) (mk_X p)
  
    | _ ->
        (* non-temporal head: only add X true if there is no X anywhere inside *)
        if contains_X p
        then p                    
        else mk_and p (mk_X (mk_true))


let zpt_pred_to_nf ~(binder:string) (pred_zpt) : Zparsetree.exp =
  (* Top-only behavior for temporal heads; otherwise, append X true
      unless an X(...) already occurs somewhere inside p. *)
  match pred_zpt.desc with
  | Zparsetree.Eapp (_, {desc = Zparsetree.Evar (Name "globally"); _}, [_]) ->
      (* e.g., G(phi)  ->  phi && X(G(phi)) *)
      let inner =
        match pred_zpt.desc with
        | Zparsetree.Eapp (_, _, [q]) -> q
        | _ -> mk_true
      in
      mk_and (mk_paren inner) (mk_X pred_zpt)

  | Zparsetree.Eapp (_, {desc = Zparsetree.Evar (Name "nxt"); _}, [_]) ->  mk_and (mk_true) pred_zpt
  | Zparsetree.Eapp (_, {desc = Zparsetree.Evar (Name "m"); _}, [_]) ->
      (* already X(...) or M(...):  true && X(original) *)
      mk_and (mk_true) (mk_X pred_zpt)

  | _ ->
      (* non-temporal head: only add X true if there is no X anywhere inside *)
      if contains_X pred_zpt
      then pred_zpt                    
      else mk_and pred_zpt (mk_X (mk_true))


      
let pred_nf_of_refine ~binder (ty:Zparsetree.type_expression) : Zparsetree.exp * string =
    match ty.desc with
    | Zparsetree.Erefinement ((vb, base_ty), pred) ->
        let pred' = if vb = binder then pred else rename_var_in_exp vb binder pred in
        (zpt_pred_to_nf ~binder pred', (* base name *) begin
          match base_ty.desc with
          | Zparsetree.Etypeconstr (Name b, []) -> b
          | _ -> failwith "pred_nf_of_refine: base must be Etypeconstr(Name,[])"
        end)
    | _ -> failwith "pred_nf_of_refine: expected refinement type"

(* Same, for a type read back out of gamma.  A gamma entry's binder field is the
   PROGRAM VARIABLE's own name (set by [add_binding]) while its predicate is
   already over [value_var] — so there is nothing to rename here, and renaming by
   the binder field (as [pred_nf_of_refine] does for source annotations) would
   rewrite occurrences of the program variable instead of the value variable. *)
let pred_nf_of_gamma_ty (ty:Zparsetree.type_expression) : Zparsetree.exp * string =
  match ty.desc with
  | Zparsetree.Erefinement ((_progvar, base_ty), pred) ->
      (zpt_pred_to_nf ~binder:value_var pred, begin
        match base_ty.desc with
        | Zparsetree.Etypeconstr (Name b, []) -> b
        | _ -> failwith "pred_nf_of_gamma_ty: base must be Etypeconstr(Name,[])"
      end)
  | _ -> failwith "pred_nf_of_gamma_ty: expected refinement type"
(* Helper: extract binder, base-name, and predicate from a refinement type in 
   Assumes we always store canonical NF refinements in . *)
let refine_parts_of_gamma_ty (ty : Zparsetree.type_expression)
  : (string * string * Zparsetree.exp) =
  match ty.desc with
  | Zparsetree.Erefinement ((vb, base_ty), pred) ->
      let base_name =
        match base_ty.desc with
        | Zparsetree.Etypeconstr (Name b, []) -> b
        | _ -> failwith "Gamma binding base is not Etypeconstr(Name,[])"
      in
      (vb, base_name, pred)
  | _ -> failwith "Gamma binding is not a refinement"

(* Environment fact for a TEMPORAL (automaton/stream) variable, stripped of its
   first-value HEAD.

   An automaton var's declared type is [phi_head && nxt(globally psi)] — [phi]
   is its value at the FIRST instant only, [psi] its inductive invariant (true
   at every instant t>=1). Placed verbatim in the environment, the head [phi]
   (e.g. [ww]'s [v = true]) is asserted as a standing hypothesis at ALL
   instants, so in a non-initial state where the variable holds a different
   value (e.g. [ww = false] in Climb) the hypothesis contradicts the state,
   making inductive-step disjuncts spuriously UNSAT — hence vacuously "safe".
   Keeping only the invariant [psi] as the environment fact is sound at every
   instant used by the inductive/tail queries; the head is verified separately
   by the dedicated head check. *)
let invariant_only_type (ty : Zparsetree.type_expression)
  : Zparsetree.type_expression =
  let (b, base, ann) = refine_parts_of_gamma_ty ty in
  let nf = zpt_pred_to_nf ~binder:b ann in
  let (_phi, psi) = base_ind_of_nf nf in
  mk_refine b base psi

(* t=0 ENVIRONMENT for the head / globally-base checks.

   Neutralize (to [true]) the environment facts of every automaton stream
   variable and every [last_*] variable, keeping only genuine constants (global
   [let]s), mode symbols, and ghosts. Those stream/last facts are INVARIANTS
   (true at t>=1) and SHIFTED-past facts — neither is valid at the first
   instant, and left in the environment they contradict the pinned first-state,
   making the base/head LHS spuriously UNSAT and thus vacuously "safe" (e.g. a
   conserved nonlinear [Q <= 1] slips through). The first-state values are
   already pinned by the relational [conj_head] in the check's LHS (with
   [last y] substituted to [init y]), so dropping these facts loses nothing
   sound at t=0. Returns the saved gamma so the caller can restore it before the
   inductive/tail check (which DOES need those facts). *)
let neutralize_stream_facts_for_t0
    (refvar_names : string list)
  : Zparsetree.type_expression Env.t =
  let saved = !gamma in
  let is_last s = String.length s >= 5 && String.sub s 0 5 = "last_" in
  List.iter
    (fun (name, ty) ->
       if List.mem name refvar_names || is_last name then
         match ty.desc with
         | Zparsetree.Erefinement ((vb, base_ty), _) ->
             gamma :=
               Env.add name
                 { desc = Zparsetree.Erefinement ((vb, base_ty), mk_true);
                   loc = dummy_loc }
                 !gamma
         | _ -> ())
    (Env.bindings !gamma);
  saved

let ensure_last_of_bound_var ?(shiftable_vars:string list option=None) (y:string) : unit =
  let ghost_name = "last_" ^ y in
  match find_binding ghost_name with
  | Some _ -> ()
  | None ->
      match find_binding y with
      | None -> ()
      | Some ty ->
          let (_vb, base_name, pred) = refine_parts_of_gamma_ty ty in
          (* [pred] comes straight out of gamma, so it is already written over
             [value_var] ("v"), not over the program variable's own name (see
             [pred_nf_of_gamma_ty] above) — shifting must treat "v" as the
             self-reference to leave alone, or it wrongly turns "v" itself
             into a bogus "last_v" free variable. *)
          let psi = step_pred_of_ann_nf pred in
          let psi = shift_current_vars_to_last_in_exp ~shiftable_vars ~binder:value_var psi in
          ensure_unbound_last_vars_declared psi;
          let base_ty =
            mk_type
              (Zparsetree.Etypeconstr
                  (Name (String.lowercase_ascii base_name), []))
          in
          let ghost_ty =
            { desc = Zparsetree.Erefinement (("v", base_ty), psi)
            ; loc  = dummy_loc
            }
          in
          add_binding ghost_name ghost_ty

 
let debug_nf (tag:string) ~(binder:string) (pred_zls:Zelus.exp) : unit =
    let nf = zls_pred_to_nf ~binder pred_zls in
    let s_now =
      (* [nf] is canonicalized, so the value variable shown is [value_var]; name
         the source binder alongside it when it differed. *)
      if binder = value_var then
        (* Printf.sprintf "{%s | %s}" value_var (Pprint.string_of_expr nf) *)
        ()
      else
        (* Printf.sprintf "{%s | %s}  (declared binder %s)"
          value_var (Pprint.string_of_expr nf) binder *)
          ()
    in
    (* debug (Printf.sprintf "[NF:%s] %s" tag s_now) *)
    ()

(* As [debug_nf], but for predicates that are NOT canonicalized to [value_var]
   (labeled-tuple returns, which keep their per-component binders). *)
let debug_nf_raw (tag:string) ~(binder:string) (pred_zls:Zelus.exp) : unit =
    let nf = zls_pred_to_nf ~binder:value_var pred_zls in
    debug (Printf.sprintf "[NF:%s] {%s | %s}" tag binder (Pprint.string_of_expr nf))

let debug_nf_synth_lhs ?(base:string = "int") (rhs : Zelus.exp) : unit =
      let pp_ty (p : Zparsetree.exp) : string =
        let ty =
          { desc = Zparsetree.Erefinement ((value_var,
                   { desc = Zparsetree.Etypeconstr
                              (Name (String.lowercase_ascii base), []);
                     loc = dummy_loc }),
                   p);
            loc = dummy_loc }
        in
       Pprint.string_of_type ty
      in
      match rhs.e_desc with
      | Zelus.Eop (Zelus.Eifthenelse, [c; t; e]) ->
          (* THEN branch: v = t  &&  X(G(v = t)) *)
          let p_then =
            let v_eq_t = (mk_eq_v_to_zls t "v") in
            mk_and v_eq_t (mk_X (mk_G v_eq_t))
          in
          debug (Printf.sprintf "[NF:synth LHS then] %s" (pp_ty p_then));
    
          (* ELSE branch: v = e  &&  X(G(v = e)) *)
          let p_else =
            let v_eq_e = mk_eq_v_to_zls e "v" in
            mk_and v_eq_e (mk_X (mk_G v_eq_e))
          in
          debug (Printf.sprintf "[NF:synth LHS else] %s" (pp_ty p_else))
    
      | Zelus.Eop (Zelus.Efby, [e1; e2]) ->
          (* e1 fby e2  -> v = e1  &&  X(G(M(v = e2))) *)
          let v_eq_e1 = mk_eq_v_to_zls e1 "v" in
          let v_eq_e2 =
            mk_eq (mk_var "v")
                  { desc = vc_gen_expression_shifted ~shift:1 e2; loc = dummy_loc }
          in
          let p = mk_and v_eq_e1 (mk_X (mk_G ( v_eq_e2))) in
          debug (Printf.sprintf "[NF:synth LHS fby] %s" (pp_ty p))
    
      | _ ->
          (* default: constants/any other expr -> v = rhs && X(G(v = rhs)) *)
          let v_eq = mk_eq_v_to_zls rhs "v" in
          let p    = mk_and v_eq (mk_X (mk_G v_eq)) in
          debug (Printf.sprintf "[NF:synth LHS] %s" (pp_ty p))
  
let rec to_zpt_type (t : Zelus.type_expression) : Zparsetree.type_expression =
  let loc = dummy_loc in
  match t.desc with
  | Zelus.Etypeconstr (Name n, args) ->
      mk_type (Zparsetree.Etypeconstr (Name n, List.map to_zpt_type args))

  | Zelus.Etypetuple ts ->
      mk_type (Zparsetree.Etypetuple (List.map to_zpt_type ts))

  | Zelus.Erefinement ((vname, base_ty), pred_exp) ->
      (* debug_nf "type" ~binder:vname pred_exp; *)
      let base_zpt = to_zpt_type base_ty in
      let pred_zpt = { desc = vc_gen_expression pred_exp; loc } in
      mk_type (Zparsetree.Erefinement ((vname, base_zpt), pred_zpt))

  | Zelus.Erefinementlabeledtuple (fields, pred_exp) ->
      (* let binder_for_log =
        match fields with (n,_)::_ -> n | [] -> "_tuple"
      in
      debug_nf "type-tuple" ~binder:binder_for_log pred_exp; *)
      let fields' =
        List.map (fun (nm, ty) -> (nm, to_zpt_type ty)) fields
      in
      let pred_zpt = { desc = vc_gen_expression pred_exp; loc } in
      mk_type (Zparsetree.Erefinementlabeledtuple (fields', pred_zpt))

  | Zelus.Etypefun (k, zopt, arg_t, out_t) ->
      mk_type (Zparsetree.Etypefun (to_zpt_kind k,
                                    zident_opt_to_string_opt zopt,
                                    to_zpt_type arg_t,
                                    to_zpt_type out_t))

  | _ -> failwith "to_zpt_type: constructor not supported here"

(* [to_zpt_type] on a SOURCE refinement, with the declared binder alpha-renamed
   to [value_var] so the result obeys the one convention used everywhere else.
   A no-op for the usual [{v:T | ...}] spelling. *)
let to_zpt_refine_canon (t : Zelus.type_expression) : Zparsetree.type_expression =
  let z = to_zpt_type t in
  match z.desc with
  | Zparsetree.Erefinement ((vb, base_ty), pred) when vb <> value_var ->
      mk_type (Zparsetree.Erefinement
                 ((value_var, base_ty), canon_declared_pred ~declared:vb pred))
  | _ -> z

 

let run_fq ?(later=false) name lhs rhs =
  let fq_query = Gen.to_fq "v" ~cid:5 ~lhs:lhs ~rhs:rhs ~env:(current_env ~later ()) () in
  (*search for fixpoint query io*)
  (* debug (Printf.sprintf "%s" fq_query); *)
  fixpoint_is_safe ~label:name fq_query

let rhs_var_name (e:Zelus.exp) : string option =
  match e.e_desc with
  | Zelus.Elocal { source = y } -> Some y
  | Zelus.Eglobal { lname = Name y } -> Some y
  | _ -> None


let run_subtyping_pred ?(later=false) ~cid ~(name:string) ~(binder:string) ~(base:string)
  (lhs_pred:Zparsetree.exp) (rhs_pred:Zparsetree.exp)=
    let lhs = mk_refine binder base lhs_pred in
    let rhs = mk_refine binder base rhs_pred in
    match rhs_pred.desc with
       | Zparsetree.Econst (Ebool true) -> true
       | _ -> run_fq ~later name lhs rhs

(* [init x = e] equations seen so far.

   In Zelus [init x = e] initializes the MEMORY of [x] — that is, [last x] at
   the first instant — and never [x] itself; at t=0 [x] is whatever its own
   equation computes.  (Typing records [EQinit] in the *initialized* set and
   never in the *defined* set, and code generation emits a static [init] into
   the machine's [reset] method only, never into [step].)  So this table is
   exactly what a t=0 query must substitute for [last_x]. *)
let init_table : (string, Zelus.exp) Hashtbl.t = Hashtbl.create 16

(* Hybrid initializers are keyed by scoped identity, so a same-named state
   in another function or an enclosing scope cannot initialize this state. *)
let hybrid_init_table : (int, Zelus.exp) Hashtbl.t = Hashtbl.create 16

let nf_match_and_check ?(last_t0=false) ?(later=false) ~cid ~(name:string) ~(binder:string) ~(base:string)
  (lhs_pred_nf:Zparsetree.exp) (rhs_pred_nf:Zparsetree.exp)
    : bool =
    (* 1. split into  && x  *)
    let (phi_lhs, psi_lhs) = split_nf lhs_pred_nf in
    let (phi_rhs, psi_rhs) = split_nf rhs_pred_nf in

    (* 2. “now” part.

       [phi] is the t=0 obligation, but a [last_y] fact in the environment is a
       t>=1 fact: at the first instant [last y] is [init y], which need not
       satisfy [y]'s invariant.  So whenever the t=0 obligation mentions a
       [last_*] symbol, discharge it the way the automaton head check does —
       neutralize every [last_*] environment fact and replace [last_y] by
       [init y] on both sides.  Self-triggering rather than opt-in, because
       every arm that can read [last] (plain synthesis, ITE, calls, fby) funnels
       through here, and wrapping them one at a time leaves holes: an ITE
       reading [last s] used to be discharged against [s]'s invariant instead of
       against [init s], which let an out-of-range [init] verify. *)
    (* Opt-in: only an equation's own t=0 obligation gets this treatment.
       [nf_match_and_check] is also reused for comparisons that are not
       "first instant vs later" at all — the fby TAIL check compares a
       shifted NF, whose [phi] slot is not a t=0 obligation and whose
       [last_*] names must keep their facts. *)
    (* The t=0 treatment is needed not only when [phi] names a [last_*]
       directly but whenever ANY [last_*] fact is in scope: the obligation can
       reach [last_y] indirectly through another variable's head fact (e.g.
       [a = last b] then [b = a - 1]), and leaving [last_y]'s t>=1 invariant in
       the environment would then discharge [b]'s t=0 obligation against it
       instead of against [init y] — unsound. *)
    let is_last_name s = String.length s >= 5 && String.sub s 0 5 = "last_" in
    let phi_mentions_last =
      last_t0
      && (collect_last_vars_zpt phi_lhs [] <> []
          || collect_last_vars_zpt phi_rhs [] <> []
          || List.exists (fun (nm, _) -> is_last_name nm) (Env.bindings !gamma))
    in
    let ok_now =
      if not phi_mentions_last then
        run_subtyping_pred ~later ~cid ~name ~binder ~base phi_lhs phi_rhs
      else begin
        let init_of_last nm =
          if String.length nm >= 5 && String.sub nm 0 5 = "last_" then
            let y = String.sub nm 5 (String.length nm - 5) in
            match Hashtbl.find_opt init_table y with
            | Some e -> Some { Zparsetree.desc = vc_gen_expression e; loc = dummy_loc }
            | None -> None
          else None
        in
        let rec subst_last (e : Zparsetree.exp) : Zparsetree.exp =
          match e.desc with
          | Zparsetree.Evar (Name s) ->
              (match init_of_last s with Some e' -> e' | None -> e)
          | Zparsetree.Eapp (ai, fn, args) ->
              { e with desc =
                  Zparsetree.Eapp (ai, subst_last fn, List.map subst_last args) }
          | Zparsetree.Etuple es ->
              { e with desc = Zparsetree.Etuple (List.map subst_last es) }
          | _ -> e
        in
        let saved_t0_gamma = neutralize_stream_facts_for_t0 [] in
        (* At t=0 [last_y] IS [init y]: pin each such ghost to its initializer
           (neutralized to [true] above) so obligations reaching it through
           other variables' head facts see the real first-instant value. *)
        List.iter
          (fun (nm, ty) ->
             match ty.desc with
             | Zparsetree.Erefinement ((vb, base_ty), _) when is_last_name nm ->
                 (match init_of_last nm with
                  | Some e0 ->
                      gamma :=
                        Env.add nm
                          { desc = Zparsetree.Erefinement
                                     ((vb, base_ty), mk_eq (mk_v ()) e0);
                            loc = dummy_loc }
                          !gamma
                  | None -> ())
             | _ -> ())
          (Env.bindings !gamma);
        let r =
          run_subtyping_pred ~cid ~name:(name ^ ":t0") ~binder ~base
            (subst_last phi_lhs) (subst_last phi_rhs)
        in
        gamma := saved_t0_gamma;
        r
      end
    in
    if not ok_now then (false )else
    (* 3. strip common x/g/m chain from the “later” part *)
    let psi_lhs', psi_rhs' = strip_matching_ltl psi_lhs psi_rhs in
    (* debug (Printf.sprintf "[NF:later stripped] LHS: %s" (Pprint.string_of_expr psi_lhs'));
    debug (Printf.sprintf "[NF:later stripped] RHS: %s" (Pprint.string_of_expr psi_rhs')); *)

    (* 4. only check the “later” part when residuals are LTL-free *)
    if is_true psi_rhs' then true
    else
    if is_ltl_free psi_lhs' && is_ltl_free psi_rhs' then
      run_subtyping_pred ~later:true ~cid ~name ~binder ~base psi_lhs' psi_rhs'
    else begin
      (* Rejected before any query is built, so there is no .fq to dump: say
         so, otherwise the absence of a saved file reads as a lost dump. *)
      Printf.printf
        "[liquid] %s: temporal residual not comparable (LHS: %s | RHS: %s); \
         rejected without running the solver, so no .fq was saved\n%!"
        name (Pprint.string_of_expr psi_lhs') (Pprint.string_of_expr psi_rhs');
      false
    end
let nf_eq_v_rhs_fby_tail_guarded_zpt ~(rhs:Zelus.exp) ~(guard_zpt:Zparsetree.exp)
    : Zparsetree.exp =
    let loc   = dummy_loc in
    let v_eq  = mk_eq (mk_v ()) { desc = vc_gen_expression rhs; loc } in
    mk_X (mk_G ( (mk_and v_eq guard_zpt)))

let process_lhs_ty e_desc base e =
  debug_nf_synth_lhs ~base e;
  match e_desc with 
    | Zelus.Etuple(_) -> failwith (Printf.sprintf "The expression is tuple")
    | Zelus.Eop(Eifthenelse,i::t::el::[]) -> singleton_type_of_const {desc = (vc_gen_expression t); loc = dummy_loc} base
    | _ -> singleton_type_of_const {desc = (vc_gen_expression e); loc = dummy_loc} base



let process_eapp ~(name:string)
                        ~v ~ base ~op var_list
                        ~(e) =
  (* let base_ty = base.in *)
  let rhs = 
  match var_list with 
    | op_l :: [] -> {desc = Zparsetree.Erefinement((v, { desc = Zparsetree.Etypeconstr (Name base, []); loc = dummy_loc }), { desc = Eapp ({ app_inline = false; app_statefull = false },
          { desc = Evar (Name op); loc = dummy_loc },
          [ { desc = vc_gen_expression (op_l); loc = dummy_loc} ]); loc= dummy_loc }); loc = dummy_loc} 
    | op_l :: op_r :: [] -> {desc = Zparsetree.Erefinement((v, { desc = Zparsetree.Etypeconstr (Name base, []); loc = dummy_loc }), { desc = Eapp ({ app_inline = false; app_statefull = false },
          { desc = Evar (Name op); loc = dummy_loc },
          [ { desc = vc_gen_expression op_l; loc = dummy_loc};
            { desc = vc_gen_expression op_r; loc = dummy_loc } ]); loc= dummy_loc }); loc = dummy_loc} 
    | _ -> failwith (Printf.sprintf "More than 2 operators of an operator call")
  in
  (name, rhs)

  let check_ite_branch_nf
    ~(name:string)          (* name/id for logging *)
    ~(binder:string)        (* 'v' ... *)
    ~(base:string)          (* "Int", "Bool", ... *)
    ~(cond:Zelus.exp)       (* the ITE condition c *)
    ~(rhs_branch:Zelus.exp) (* t_then or t_else *)
    ~(ann_pred:Zelus.exp)   (* original annotation predicate (Zelus) *)
    ~(guard_is_then:bool)   (* true for THEN, false for ELSE *)
    : bool =
    (* 1) Synthesized NF for this branch *)
    let lhs_nf = nf_eq_v_rhs rhs_branch "v" in

    (* 2) Normalize the annotation once *)
    let ann_nf   = zls_pred_to_nf ~binder ann_pred in
    let (phi_now, _psi_later) = split_nf ann_nf in

    (* 3) Guarded HEAD implication:
          THEN:  v = rhs sub (c => phi_now)
          ELSE:  v = rhs sub (!c => phi_now)
          (These are plain Fixpoint checks over the "now" part.)
    *)
    let lhs_head =
      singleton_type_of_const { desc = vc_gen_expression rhs_branch; loc = dummy_loc } base
    in
    let base_ty =
      mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base), []))
    in
    let guard =
      if guard_is_then
      then { desc = vc_gen_expression cond; loc = dummy_loc }
      else mk_app (mk_var "not") [ { desc = vc_gen_expression cond; loc = dummy_loc } ]
    in
    let rhs_head =
      mk_type (Zparsetree.Erefinement
                ((binder, base_ty),
                mk_app (mk_var "=>") [ guard; phi_now ]))
    in
    (* let ok_head = run_fq name lhs_head rhs_head in *)
    let lhs_nf = zpt_pred_to_nf ~binder (mk_app (mk_var "=>") [ guard; phi_now ]) in
    let rhs_nf = zpt_pred_to_nf ~binder (mk_app (mk_var "=>") [ guard; _psi_later ]) in
    (* if not ok_head then false else *)
    (* 4) NF-aware NEXT check:
          Compare the synthesized NF of the branch with the normalized
          annotation; strip matching X/G/M prefixes, and when both residuals
          are LTL-free, check subtyping; accept if RHS residual becomes true.
    *)
    nf_match_and_check ~cid:5 ~name ~binder ~base lhs_nf rhs_nf
    
    
  let handle_constdecl_ite ~(id:string)
  ~(binder:string)
  ~(base_name:string)
  ~(ann_pred:Zelus.exp)
  (i:Zelus.exp) (t_then:Zelus.exp) (t_else:Zelus.exp)
  (ty_ann_zpt:Zparsetree.type_expression)
  : unit =
  (* 1) Print synthesized NF for THEN and ELSE branches *)
  let nf_then = nf_eq_v_rhs t_then "v" in
  let nf_else = nf_eq_v_rhs t_else "v" in
  debug (Printf.sprintf "[NF:constdecl LHS then] %s"
  (pp_nf_as_type ~binder ~base:base_name nf_then));
  debug (Printf.sprintf "[NF:constdecl LHS else] %s"
  (pp_nf_as_type ~binder ~base:base_name nf_else));

  (* 2) Normalize the declared annotation and take only the NOW-part *)
  let ann_nf   = zls_pred_to_nf ~binder ann_pred in
  let (phi_now, _psi_later) = split_nf ann_nf in

  (* 3) Build the two implication goals against phi_now ONLY *)
  let lhs_then = singleton_type_of_const { desc = vc_gen_expression t_then; loc = dummy_loc } base_name
  in
  let lhs_else = singleton_type_of_const { desc = vc_gen_expression t_else; loc = dummy_loc } base_name
  in
  let base_ty_zpt = mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base_name), []))
  in
  let rhs_then =
  mk_type (Zparsetree.Erefinement
  ((binder, base_ty_zpt),
  mk_app (mk_var "=>")
  [ { desc = vc_gen_expression i; loc = dummy_loc }
  ; phi_now ]))
  in
  let rhs_else =
  mk_type (Zparsetree.Erefinement
  ((binder, base_ty_zpt),
  mk_app (mk_var "=>")
  [ mk_app (mk_var "not") [ { desc = vc_gen_expression i; loc = dummy_loc } ]
  ; phi_now ]))
  in

  (* 4) Run the two checks; if both pass, install the annotated binding *)
  (* after computing base_name, binder=v, and having pred (Zelus) *)
let ok_then =
  check_ite_branch_nf
    ~name:(id ^ ":then")
    ~binder:binder ~base:base_name
    ~cond:i ~rhs_branch:t_then ~ann_pred:ann_pred ~guard_is_then:true
in
let ok_else =
  check_ite_branch_nf
    ~name:(id ^ ":else")
    ~binder:binder ~base:base_name
    ~cond:i ~rhs_branch:t_else ~ann_pred:ann_pred ~guard_is_then:false
in
if ok_then && ok_else then
  let ann_nf = zls_pred_to_nf ~binder:binder ann_pred in
  let base_ty =
    mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base_name), []))
  in
  let rhs_ty =
    { desc = Zparsetree.Erefinement ((binder, base_ty), ann_nf); loc = dummy_loc }
  in
  add_binding id rhs_ty
else
  failwith (Printf.sprintf "Liquid type error: const %s (ITE) violates its annotation" id)


let process_bool name v base var e = 
  let rhs = 
  match var with 
  | Zelus.Econst(Ebool(b)) -> {desc = Zparsetree.Erefinement((v, { desc = Zparsetree.Etypeconstr (Name base, []); loc = dummy_loc }), { desc = Zparsetree.Econst(Ebool(b)); loc= dummy_loc }); loc = dummy_loc} 
  | Eglobal{lname = (Name id)} -> {desc = Zparsetree.Erefinement((v, { desc = Zparsetree.Etypeconstr (Name base, []); loc = dummy_loc }), { desc = Zparsetree.Evar(Name id); loc= dummy_loc }); loc = dummy_loc} 
  | Eglobal{lname = (Modname qualid)} -> {desc = Zparsetree.Erefinement((v, { desc = Zparsetree.Etypeconstr (Name base, []); loc = dummy_loc }), { desc = Zparsetree.Evar(Name qualid.id); loc= dummy_loc }); loc = dummy_loc} 
  | Elocal{source = id} -> {desc = Zparsetree.Erefinement((v, { desc = Zparsetree.Etypeconstr (Name base, []); loc = dummy_loc }), { desc = Zparsetree.Evar(Name id); loc= dummy_loc }); loc = dummy_loc} 
  | _ -> failwith (Printf.sprintf "Not a boolean value/variable inside the predicate")

  in
  let lhs_ty   = process_lhs_ty e.e_desc base e in
  let fq_query = Gen.to_fq "v" ~cid:1 ~lhs:lhs_ty ~rhs:rhs ~env:(current_env ()) () in
  (*debug (Printf.sprintf "%s" fq_query);*)
  match var with 
  | Zelus.Econst(Ebool(true)) -> add_binding name rhs
  | _ ->
    if fixpoint_is_safe ~label:name fq_query then
      add_binding name rhs
    else
      failwith (Printf.sprintf "Liquid type error: %s does not satisfy its annotation" name)

      
let process_bool_fun name v arg out var e a opt = 
  let rhs = 
  match var with 
  | Zelus.Econst(Ebool(b)) -> {desc = Zparsetree.Erefinement((v, { desc = Zparsetree.Etypefun (a, opt, {desc = Zparsetree.Etypeconstr(Name arg, []);loc = dummy_loc},  {desc = Zparsetree.Etypeconstr(Name out, []);loc = dummy_loc}); loc = dummy_loc }), { desc = Zparsetree.Econst(Ebool(b)); loc= dummy_loc }); loc = dummy_loc} 
  | Eglobal{lname = (Name id)} -> {desc = Zparsetree.Erefinement((v, { desc = Zparsetree.Etypefun (a, opt, {desc = Zparsetree.Etypeconstr(Name arg, []);loc = dummy_loc}, {desc = Zparsetree.Etypeconstr(Name out, []);loc = dummy_loc}); loc = dummy_loc }), { desc = Zparsetree.Evar(Name id); loc= dummy_loc }); loc = dummy_loc} 
  | Eglobal{lname = (Modname qualid)} -> {desc = Zparsetree.Erefinement((v, { desc = Zparsetree.Etypefun (a, opt, {desc = Zparsetree.Etypeconstr(Name arg, []);loc = dummy_loc}, {desc = Zparsetree.Etypeconstr(Name out, []);loc = dummy_loc}); loc = dummy_loc }), { desc = Zparsetree.Evar(Name qualid.id); loc= dummy_loc }); loc = dummy_loc} 
  | Elocal{source = id} -> {desc = Zparsetree.Erefinement((v, { desc = Zparsetree.Etypefun (a, opt, {desc = Zparsetree.Etypeconstr(Name arg, []);loc = dummy_loc}, {desc = Zparsetree.Etypeconstr(Name out, []);loc = dummy_loc}); loc = dummy_loc }), { desc = Zparsetree.Evar(Name id); loc= dummy_loc }); loc = dummy_loc} 
  | _ -> failwith (Printf.sprintf "Not a boolean value/variable inside the predicate")

  in
  let lhs_ty   = process_lhs_ty e.e_desc out e in
  let fq_query = Gen.to_fq "v" ~cid:1 ~lhs:lhs_ty ~rhs:rhs ~env:(current_env ()) () in
  (*debug (Printf.sprintf "%s" fq_query);*)
  match var with 
    | Zelus.Econst(Ebool(true)) -> add_binding name rhs
    | _ ->
          if fixpoint_is_safe ~label:name fq_query then
            add_binding name rhs
          else
            failwith (Printf.sprintf "Liquid type error: %s does not satisfy its annotation" name)

let process_and_run ~name:id ~v ~base:base ~op list  ~e= 
  let name, rhs = process_eapp ~name:id ~v ~base:base ~op list  ~e in
  let lhs  = process_lhs_ty e.e_desc base e in
  let is_safe = run_fq name lhs rhs in
  if is_safe then
    add_binding name rhs
  else
    failwith (Printf.sprintf "Liquid type error: %s does not satisfy its annotation" name)
  


let singleton_with ~(binder:string) (e:Zparsetree.exp) (base_name:string)
  : Zparsetree.type_expression =
  let base_ty = mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base_name), [])) in
  let v_var   = { desc = Zparsetree.Evar (Name binder); loc = dummy_loc } in
  let eq_op   = { desc = Zparsetree.Evar (Name "=");  loc = dummy_loc } in
  let pred    = { desc = Zparsetree.Eapp ({ app_inline = false; app_statefull = false },
                                          eq_op, [v_var; e]);
                  loc = dummy_loc } in
  mk_type (Zparsetree.Erefinement ((binder, base_ty), pred))

let actual_name_or_ghost (e:Zelus.exp) (base:string) : string =
  match rhs_var_name e with
  | Some nm -> nm
  | None ->
      let g = gensym "arg" in
      let ez = { Zparsetree.loc = dummy_loc; desc = vc_gen_expression e } in
      let ty = singleton_with ~binder:g ez base in
      add_binding g ty;
      g

let instantiate_fun_ret_nf (fsig:fun_sig) (args:Zelus.exp list) : Zparsetree.exp =
  if List.length args <> List.length fsig.params then
    failwith "Arity mismatch at call";
  (* Build map: param name -> actual name/ghost *)
  let name_map : (string * string) list =
    List.mapi (fun i pi ->
      let ai = List.nth args i in
      let act = actual_name_or_ghost ai pi.p_base in
      (pi.p_name, act)
    ) fsig.params
  in
  let subst_name (nm:string) : string option =
    List.assoc_opt nm name_map
  in
  zpt_subst_names fsig.ret_nf subst_name

let rewrite_caller_ann_with_actuals
          (fsig:fun_sig)
          (args:Zelus.exp list)
          (caller_ann_nf:Zparsetree.exp)
        : Zparsetree.exp =
        let name_map =
          List.mapi (fun i pi ->
            let ai = List.nth args i in
            (pi.p_name, actual_name_or_ghost ai pi.p_base)
          ) fsig.params
        in
        zpt_subst_names caller_ann_nf (fun nm -> List.assoc_opt nm name_map)let add_fby_head_nf_binding ~(binder:string) ~(base:string) (e_head:Zelus.exp) =
    (* v = e_head *)
    let v_eq_e =
      mk_eq { desc = Zparsetree.Evar (Name "v"); loc = dummy_loc }
            { desc = vc_gen_expression e_head; loc = dummy_loc }
    in
    let hd = gensym "tmp" in
    ignore (add_bool_ghost hd mk_true);         
    let hd_var   = { desc = Zparsetree.Evar (Name hd); loc = dummy_loc } in
    let hd_def   = mk_eq hd_var (mk_paren v_eq_e) in

    let pred = mk_and v_eq_e (mk_and (mk_paren hd_def)
                            (mk_X (mk_G (hd_var)))) in
    let base_ty =
      mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base), []))
    in
    let ty =
      { desc = Zparsetree.Erefinement ((binder, base_ty), pred); loc = dummy_loc }
    in
    add_binding binder ty;
  ty

  let subst_tuple_binders ~(bvars:string list) ~(xs:string list) (phi:Zparsetree.exp) : Zparsetree.exp =
    if List.length bvars <> List.length xs then
      failwith "subst_tuple_binders: arity mismatch";
    let m = List.combine bvars xs in
    zpt_subst_names phi (fun nm -> List.assoc_opt nm m)

let process_tuple_let_fby (pat : Zelus.pattern) (rhs : Zelus.exp) : unit =
    (* 1) Parse tuple binders and the labeled-tuple refinement annotation *)
    let (xs, ann_zelus) =
      match pat.p_desc with
      | Etypeconstraintpat (bp, ann) ->
          (match bp.p_desc with
           | Etuplepat ps -> (List.map zelus_var_name_of_pat ps, ann)
           | _ -> failwith "Tuple fby: expected tuple pattern")
      | _ -> failwith "Tuple fby: expected type-constrained tuple pattern"
    in
  
    (* 2) RHS must be (e1_tuple) fby (e2_tuple) *)
    let (e1_comps, e2_comps) =
      match rhs.e_desc with
      | Zelus.Eop (Zelus.Efby, [e1; e2]) ->
          let to_tuple es =
            match es.e_desc with
            | Zelus.Etuple ts -> ts
            | _ -> failwith "Tuple fby: each branch must be a tuple expression"
          in
          (to_tuple e1, to_tuple e2)
      | _ -> failwith "Tuple fby: RHS must be (tuple1) fby (tuple2)"
    in
  
    let ar1 = List.length e1_comps
    and ar2 = List.length e2_comps
    and arx = List.length xs in
    if ar1 <> ar2 || arx <> ar1 then
      failwith "Tuple fby: arity mismatch";
  
    (* 3) Convert annotation to ZPT, extract field bases and  *)
    let ann_zpt = to_zpt_type ann_zelus in
    let (bvars, bases, phi) =
      match ann_zpt.desc with
      | Zparsetree.Erefinementlabeledtuple (fields, phi) ->
          let bnames = List.map fst fields in
          let bsorts =
            List.map (fun (_n, ty) ->
              match ty.desc with
              | Zparsetree.Etypeconstr (Name b, []) -> b
              | _ -> failwith "Tuple fby: each field base must be Etypeconstr(Name,[])"
            ) fields
          in
          (bnames, bsorts, phi)
      | _ -> failwith "Tuple fby: expected labeled-tuple refinement {(v1:1)*... | }"
    in
  
    (* 4) **Install ghosts FIRST** for head values of ALL components:
          Each call adds vi = e1_i && (hd_i = (vi = e1_i)) && X(G(M(hd_i))) to  *)
    let _ghosts_now : Zparsetree.type_expression list =
      List.mapi (fun i ei1 ->
        let bi   = List.nth bvars i in
        let base = List.nth bases i in
        add_fby_head_nf_binding ~binder:bi ~base ei1
      ) e1_comps
    in
  
    (* 5) Build the **single** NF check on the **last component** *)
    let k       = arx - 1 in
    let bk      = List.nth bvars k in
    let base_k  = List.nth bases k in
    let e1_k    = List.nth e1_comps k in
    let e2_k    = List.nth e2_comps k in
  
    let v_k      = mk_var bk in
    let v_eq_e1  = mk_eq v_k { desc = vc_gen_expression e1_k; loc = dummy_loc } in
    let shifted_ghosts = collect_shifted_ghost_names ~shift:1 e2_k in
    List.iter
      (fun g -> ensure_named_ghost ~ghost_name:g ~base_name:base_k)
      shifted_ghosts;

    let v_eq_e2 =
      mk_eq v_k { desc = vc_gen_expression_shifted ~shift:1 e2_k; loc = dummy_loc } in
    let lhs_nf_k = mk_and v_eq_e1 (mk_X (mk_G ( v_eq_e2))) in
  
    let ann_nf_k = zpt_pred_to_nf ~binder:bk phi in
    
    let ok_nf =
      nf_match_and_check
        ~cid:5
        ~name:(bk ^ ":tuple-fby")
        ~binder:bk ~base:base_k
        lhs_nf_k ann_nf_k
    in
    if not ok_nf then
      failwith "Liquid type error: tuple fby NF check failed (last component)";
  
    (* 6) If OK, install the normalized annotation for each bound name *)
    let ann_nf = zpt_pred_to_nf ~binder:(List.hd bvars) phi in
    let ann_nf_subst = subst_tuple_binders ~bvars ~xs ann_nf in

    for i = 0 to arx - 1 do
      let xi   = List.nth xs i in
      let base = List.nth bases i in
      let base_ty =
        mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base), []))
      in
      let ty_i =
        mk_type (Zparsetree.Erefinement ((xi, base_ty), ann_nf_subst))
      in
      add_binding xi ty_i
    done


  
  
  let process_tuple_let_eq (pat : Zelus.pattern) (rhs : Zelus.exp) : unit =
    match rhs.e_desc with
    | Zelus.Eop (Zelus.Efby, [e1; e2]) ->
        (* quick check that both are tuples *)
        (match e1.e_desc, e2.e_desc with
         | Zelus.Etuple _, Zelus.Etuple _ ->
             process_tuple_let_fby pat rhs;
             (* done *)
             ()
         | _ -> failwith "FBY should include tuple pairs");
    | _ -> 

    (
      let (xs, ann_zelus) =
      match pat.p_desc with
      | Etypeconstraintpat (bp, ann) ->
          (match bp.p_desc with
           | Etuplepat ps ->
               let names = List.map zelus_var_name_of_pat ps in 
                (names, ann)
           | _ -> failwith "Tuple let: expected tuple pattern")
      | _ -> failwith "Tuple let: expected type-constrained tuple pattern"
    in
    let es =
      match rhs.e_desc with
      | Zelus.Etuple es -> es
      | _ -> failwith "Tuple let: RHS must be a tuple expression"
    in
    List.iter (fun ei -> debug_nf_synth_lhs ei) es;
    if List.length xs <> List.length es then
      failwith "Tuple let: arity mismatch";
  
    
    let ann_zpt = to_zpt_type ann_zelus in
    let (bvars, bases, phi) =
      match ann_zpt.desc with
      | Zparsetree.Erefinementlabeledtuple (fields, phi) ->
          let bnames = List.map fst fields in
          let bsorts =
            List.map (fun (_n, ty) ->
              match ty.desc with
              | Zparsetree.Etypeconstr (Name b, []) -> b
              | _ -> failwith "Tuple let: each component base must be Etypeconstr(Name,[])") fields
          in
          (bnames, bsorts, phi)
      | _ -> failwith "Tuple let: expected labeled-tuple refinement {(vx,vy,...) | }"
    in
    let ar = List.length xs in
    if List.length bvars <> ar || List.length bases <> ar then
      failwith "Tuple let: annotation arity mismatch";
  
    
    let ghosts =
      List.mapi (fun i ei ->
        let bi   = List.nth bvars i in
        let base = List.nth bases i in
        let ei_z = { desc = vc_gen_expression ei; loc = dummy_loc } in
        singleton_with ~binder:bi ei_z base
      ) es
    in
    List.iteri (fun i ty ->
      let bi = List.nth bvars i in
      add_binding bi ty
    ) ghosts;
  
    
    let k       = ar - 1 in
    let bk      = List.nth bvars k in
    let base_k  = List.nth bases k in
    let lhs_k   = List.nth ghosts k in   
    let rhs_k   =
      mk_type (Zparsetree.Erefinement ((bk,
                 mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base_k), []))),
                 phi))
    in
    if not (run_fq bk lhs_k rhs_k) then
      failwith "Liquid type error: tuple refinement not satisfied";
  
    
      let phi_subst = subst_tuple_binders ~bvars ~xs phi in

      for i = 0 to ar - 1 do
        let xi   = List.nth xs i in
        let base = List.nth bases i in
        let ty_i =
          mk_type (Zparsetree.Erefinement
            ((xi,
              mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base), []))),
             phi_subst))
        in
        add_binding xi ty_i
      done)


let check_against_phi ~(fname:string)
    ~(binder:string)
    ~(base:string)
    ~(phi:Zparsetree.exp)
    (e_val:Zelus.exp) : bool =
        let lhs =
        singleton_type_of_const
        { desc = vc_gen_expression e_val; loc = dummy_loc }
        base
        in
        let rhs =
        { desc = Zparsetree.Erefinement
        ((binder,
        { desc = Zparsetree.Etypeconstr (Name (String.lowercase_ascii base), []); loc = dummy_loc }),
        phi);
        loc = dummy_loc }
        in
run_fq fname lhs rhs
let install_fby_binding ~(name:string)
                        ~(binder:string)
                        ~(base:string)
                        ~(ann_pred:Zparsetree.exp)
                        rhs1 rhs2
  : unit =

  let pred = build_fby_pred_with_ghosts ~binder ~base rhs1 rhs2 in
  let rhs_ty =
    { desc = Zparsetree.Erefinement
              ((binder,
                { desc = Zparsetree.Etypeconstr (Name (String.lowercase_ascii base), []); loc = dummy_loc }),
               pred);
      loc = dummy_loc }
  in
  add_binding name rhs_ty

  let zpt_of_cond (c:Zelus.exp) : Zparsetree.exp =
    { desc = vc_gen_expression c; loc = dummy_loc }
  
  let zpt_of_not (p:Zparsetree.exp) : Zparsetree.exp =
    mk_app (mk_var "not") [p]
  
  let zpt_eq_v_rhs (rhs_zls:Zelus.exp) : Zparsetree.exp =
    mk_eq (mk_v ()) { desc = vc_gen_expression rhs_zls; loc = dummy_loc }

  let nf_guarded_eq
      ~(binder:string)
      ~(cond_zpt:Zparsetree.exp)
      ~(rhs_zls:Zelus.exp)
    : Zparsetree.exp =
    let guard_and_eq = mk_and cond_zpt (zpt_eq_v_rhs rhs_zls) in
    zpt_pred_to_nf ~binder  (mk_and (mk_paren guard_and_eq) (mk_X (mk_G (mk_paren guard_and_eq))))
  
  

  let handle_let_ite
  ~(x:string)
  ~(ret_binder:string)
  ~(base_name:string)
  ~(ann_pred:Zelus.exp)
  (i:Zelus.exp) (t_then:Zelus.exp) (t_else:Zelus.exp)
  : unit =
  (* 1) Synthesized NFs for each branch: v = <rhs> && X(G(v = <rhs>)) *)
  (* let nf_then = nf_eq_v_rhs t_then "v" in
  let nf_else = nf_eq_v_rhs t_else "v" in
  debug (Printf.sprintf "[NF:let LHS then] %s"
           (pp_nf_as_type ~binder:ret_binder ~base:base_name nf_then));
  debug (Printf.sprintf "[NF:let LHS else] %s"
           (pp_nf_as_type ~binder:ret_binder ~base:base_name nf_else)); *)

  (* 2) Normalize the declared annotation once *)
  let ann_nf = zls_pred_to_nf ~binder:ret_binder ann_pred in
  let (phi_now, _psi_later) = split_nf ann_nf in

  (* 3) Implication checks for the “now” part under guards *)
  let lhs_then =
    singleton_type_of_const { desc = vc_gen_expression t_then; loc = dummy_loc } base_name
  in
  let lhs_else =
    singleton_type_of_const { desc = vc_gen_expression t_else; loc = dummy_loc } base_name
  in
  let base_ty_zpt =
    mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base_name), []))
  in
  let rhs_then =
    mk_type (Zparsetree.Erefinement
               ( (ret_binder, base_ty_zpt)
               , mk_app (mk_var "=>")
                        [ { desc = vc_gen_expression i; loc = dummy_loc }
                        ; phi_now ]))
  in
  let rhs_else =
    mk_type (Zparsetree.Erefinement
               ( (ret_binder, base_ty_zpt)
               , mk_app (mk_var "=>")
                        [ mk_app (mk_var "not") [ { desc = vc_gen_expression i; loc = dummy_loc } ]
                        ; phi_now ]))
  in
  (* let ok_then_now = run_fq x lhs_then rhs_then in
  let ok_else_now = run_fq x lhs_else rhs_else in
  if not (ok_then_now && ok_else_now) then
    failwith (Printf.sprintf "Liquid type error: let-bound %s (ITE-now) violates its annotation" x); *)

  let ok_then =
    check_ite_branch_nf
      ~name:(x ^ ":then")
      ~binder:ret_binder ~base:base_name
      ~cond:i ~rhs_branch:t_then ~ann_pred:ann_pred ~guard_is_then:true
  in
  let ok_else =
    check_ite_branch_nf
      ~name:(x ^ ":else")
      ~binder:ret_binder ~base:base_name
      ~cond:i ~rhs_branch:t_else ~ann_pred:ann_pred ~guard_is_then:false
  in
  if not (ok_then&& ok_else) then
    failwith (Printf.sprintf "Liquid type error: let-bound %s (ITE-next) violates its annotation" x);
  let rhs_ty_zpt =
    { desc = Zparsetree.Erefinement ((ret_binder, base_ty_zpt), ann_nf)
    ; loc  = dummy_loc }
  in
  add_binding x rhs_ty_zpt
(* [ann_nf] must already be canonicalized to [value_var] by the caller (which
   is the only one that still knows the source-declared binder), and [binder]
   must be [value_var] to match it. *)
let ite_check_via_nf
  ~(last_t0:bool)
  ~(name:string)
  ~(binder:string)
  ~(base:string)
  ~(ann_nf:Zparsetree.exp)
  ~(cond:Zelus.exp)
  ~(t_then:Zelus.exp)
  ~(t_else:Zelus.exp)
    : bool =
    (* Build guarded branch NFs *)
    let c_zpt   = zpt_of_cond cond in
    let notc_zpt = zpt_of_not c_zpt in

    let then_nf = nf_guarded_eq ~binder ~cond_zpt:c_zpt   ~rhs_zls:t_then in
    let else_nf = nf_guarded_eq ~binder ~cond_zpt:notc_zpt ~rhs_zls:t_else in

    (* (Optional) debug pretty-prints *)
    debug (Printf.sprintf "[NF:ITE then guarded] %s"
              (pp_nf_as_type ~binder ~base then_nf));
    debug (Printf.sprintf "[NF:ITE else guarded] %s"
              (pp_nf_as_type ~binder ~base else_nf));

    (* Both branches must satisfy the annotation NF *)
    let ok_then = nf_match_and_check ~last_t0 ~cid:5 ~name:(name^":then") ~binder ~base then_nf ann_nf in
    let ok_else = nf_match_and_check ~last_t0 ~cid:5 ~name:(name^":else") ~binder ~base else_nf ann_nf in
    ok_then && ok_else

(* v = e1  &&  X(G(M(v = e2)))  → normalize whole thing to NF *)
let nf_fby_eq ~(binder:string) ~(e1:Zelus.exp) ~(e2:Zelus.exp) : Zparsetree.exp =
  let v_eq_e1 = zpt_eq_v_rhs e1 in
  let v_eq_e2 = zpt_eq_v_rhs_shifted ~shift:1 e2 in
  let whole   = mk_and v_eq_e1 (mk_X (mk_G v_eq_e2)) in
  (* Feed through the same normalizer so we consistently end up as  && X  *)
  zpt_pred_to_nf ~binder whole

let refine_to_marvelus_nf (binder:string) (pred:Zparsetree.exp) : Zparsetree.exp =
  (* first eliminate tmp/hd witnesses *)
  let cleaned = inline_witness_bools pred in
  zpt_pred_to_nf ~binder cleaned

(* Extract (binder, base, NF) from a type in , in Marvelus NF form *)
let env_refine_nf_of_type (ty:Zparsetree.type_expression)
  : (string * string * Zparsetree.exp) =
  match ty.desc with
  | Zparsetree.Erefinement ((vb, base_ty), pred) ->
      let base =
        match base_ty.desc with
        | Zparsetree.Etypeconstr (Name b, []) -> b
        | _ -> failwith "env_refine_nf_of_type: unexpected base"
      in
      let nf = refine_to_marvelus_nf vb pred in
      (vb, base, nf)
  | _ -> failwith "env_refine_nf_of_type: expected refinement"




  let nf_eq_v_rhs_fby_tail ~(shift:int) (e2: Zelus.exp) : Zparsetree.exp =
    let v = mk_v () in
    let v_eq =
      mk_eq v { desc = vc_gen_expression_shifted ~shift e2; loc = dummy_loc }
    in
    mk_and v_eq (mk_X (mk_G v_eq))

(* [ann_nf] must already be canonicalized to [value_var] by the caller, and
   [ret_binder] must be [value_var] to match it. *)
let process_let_rec_fby
  ~(x:string)
  ~(ret_binder:string)
  ~(base_name:string)
  ~(ann_nf:Zparsetree.exp)
  (e1:Zelus.exp) (e2:Zelus.exp)
  : unit
=
  ensure_last_from_annotation ~source_name:x ~base_name ~binder:ret_binder ~ann_nf ~shiftable_vars:None;
  let (phi_now, _psi_later) = split_nf ann_nf in
 
 (* --- Provisional install of x with full annotation NF --- *)
  let base_ty =
    mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base_name), []))
  in
  let rhs_ty =
    { desc = Zparsetree.Erefinement ((ret_binder, base_ty), ann_nf)
    ; loc  = dummy_loc
    }
  in
  (* --- HEAD check: e1 sub phi_now (now-part only) --- *)
  let saved_gamma   = !gamma in
  let saved_gamma1 = !gamma1 in
  (match phi_now.desc with
  | Zparsetree.Econst (Ebool true) ->
      add_binding x rhs_ty
  | _ -> (
        let ok_head =
          check_against_phi
            ~fname:(x ^ ":rec-fby-head")
            ~binder:ret_binder
            ~base:base_name
            ~phi:phi_now
            e1
        in
        if not ok_head then
          failwith (Printf.sprintf "Liquid type error: let-rec %s head violates its annotation" x);
        add_binding x rhs_ty;           ));      

  (* --- TAIL check: compare tail-only NF vs full annotation NF --- *)
  (* Build tail-only NF: v = e2  &&  X(G(M(v = e2))) *)
  let shifted_ghosts = collect_shifted_ghost_names ~shift:1 e2 in
  List.iter
    (fun g -> ensure_named_ghost ~ghost_name:g ~base_name)
    shifted_ghosts;

  let lhs_tail_nf = nf_eq_v_rhs_fby_tail ~shift:1 e2 in
  (* Compare the tail against the annotation's INVARIANT, not the whole
     annotation.  [ann_nf] is [phi && nxt(globally psi)], where [phi] is the
     value at t=0 — and that is already discharged by the HEAD check above,
     against [e1].  [lhs_tail_nf]'s own head is the tail's first value, i.e.
     the value at t=1, so matching it against [phi] demands that t=1 satisfy a
     t=0 fact: for [ex = 1 fby (ex+1) : {v | v = 1 && nxt(globally(v > last_ex))}]
     it asked to prove [last_ex + 1 = 1].  That obligation is false, and used to
     pass only because the [last_ex] ghost was installed as the self-
     contradictory [last_ex > last_ex], making the whole environment
     inconsistent and every query vacuously safe. *)
  let (_phi_ann_tail, psi_ann_tail) = base_ind_of_nf ann_nf in
  let ann_tail_nf = mk_and psi_ann_tail (mk_X (mk_G psi_ann_tail)) in
  let ok_tail =
    nf_match_and_check
      ~later:true
      ~cid:5
      ~name:(x ^ ":rec-fby-tail")
      ~binder:ret_binder
      ~base:base_name
      lhs_tail_nf ann_tail_nf
  in
  if not ok_tail then begin
    (* rollback provisional binding *)
    gamma   := saved_gamma;
    gamma1 := saved_gamma1;
    failwith (Printf.sprintf "Liquid type error: let-rec %s tail violates its annotation" x)
  end;
  (* success: keep the binding we already installed *)
  ()
  
let process_let_rec_tuple_fby (pat : Zelus.pattern) (rhs : Zelus.exp) : unit =
  (* 0) Unpack pattern *)
  let (xs, ann_zelus) =
    match pat.p_desc with
    | Etypeconstraintpat (bp, ann) ->
        (match bp.p_desc with
         | Etuplepat ps ->
             (List.map zelus_var_name_of_pat ps, ann)
         | _ -> failwith "let rec tuple fby: expected tuple pattern")
    | _ -> failwith "let rec tuple fby: expected type-constrained tuple pattern"
  in

  (* RHS must be tuple fby tuple *)
  let (e1_comps, e2_comps) =
    match rhs.e_desc with
    | Zelus.Eop (Zelus.Efby, [e1; e2]) ->
        let to_tuple es =
          match es.e_desc with
          | Zelus.Etuple ts -> ts
          | _ -> failwith "let rec tuple fby: each branch must be a tuple"
        in
        (to_tuple e1, to_tuple e2)
    | _ -> failwith "let rec tuple fby: RHS must be (tuple1) fby (tuple2)"
  in
  let k = List.length xs in
  if List.length e1_comps <> k || List.length e2_comps <> k then
    failwith "let rec tuple fby: arity mismatch";

  (* 1) Parse annotation *)
  let ann_zpt = to_zpt_type ann_zelus in
  let (bvars, bases, phi) =
    match ann_zpt.desc with
    | Zparsetree.Erefinementlabeledtuple (fields, phi) ->
        let bvars = List.map fst fields in
        let bases =
          List.map (fun (_n, ty) ->
            match ty.desc with
            | Zparsetree.Etypeconstr (Name b, []) -> b
            | _ -> failwith "tuple fby: base must be Etypeconstr(Name,[])"
          ) fields
        in
        (bvars, bases, phi)
    | _ -> failwith "tuple fby: expected labeled-tuple refinement {(v1:1)*... | }"
  in

  (* 2) Normalize annotation  *)
  let ann_nf   = zpt_pred_to_nf ~binder:(List.nth bvars (k-1)) phi in
  let (phi_now, _psi_later) = split_nf ann_nf in

  (* 3) Head ghosts vi = ti *)
  List.iteri (fun i ei1 ->
    let bi   = List.nth bvars i in
    let base = List.nth bases i in
    ignore (add_fby_head_nf_binding ~binder:bi ~base ei1)
  ) e1_comps;

  (* 4) Head check on the last component only *)
  let idx_last = k - 1 in
  let last = (List.nth e1_comps idx_last) in
  let bi = (List.nth bvars idx_last) in
  let lhs_head_nf = nf_eq_v_rhs last bi in
  let ok_head =
    nf_match_and_check
      ~cid:5
      ~name:"tuple-fby-head"
      ~binder:(List.nth bvars idx_last)
      ~base:(List.nth bases idx_last)
      lhs_head_nf ann_nf
  in
  if not ok_head then failwith "Liquid type error: tuple fby head check failed";

  (* 5) Tail placeholders t_i with _now specialization *)
  let t_names = List.map (fun xi -> "t_" ^ xi) xs in
  List.iteri (fun j _ ->
    let base_j = List.nth bases j in
    let pred_j = phi_now_for_tj ~phi_now ~bvars ~t_names ~j in
    let ty_j =
      let open Zparsetree in
      let base_ty =
        { loc = dummy_loc; desc = Etypeconstr (Name (String.lowercase_ascii base_j), []) }
      in
      { loc = dummy_loc; desc = Erefinement (("v", base_ty), pred_j) }
    in
    add_binding (List.nth t_names j) ty_j
  ) xs;

  (* 6) Tail value ghosts vv_i = u_i[x->t] *)
  let vv_names = List.map (fun xi -> "vv_" ^ xi) xs in
  List.iteri (fun i ui ->
    let base_i = List.nth bases i in
    let ui_zpt = { Zparsetree.loc = dummy_loc; desc = vc_gen_expression ui } in
    let ui_sub = subst_xs_to_ts ~rhs_zpt:ui_zpt ~xs ~t_names in
    let ui_sub_paren = paren_for_prec ui_sub in
    let ty_vv  = singleton_eq_zpt ~binder:(List.nth vv_names i) ~base:base_i ~rhs:ui_sub_paren in
    add_binding (List.nth vv_names i) ty_vv
  ) e2_comps;

  (* 7) Tail NF check on last component only *)
  
  let idx_last = k - 1 in
  let vv_k     = List.nth vv_names idx_last in
  let base_k   = List.nth bases idx_last in
  let t_k      = List.nth t_names idx_last in

  (* Build LHS: { vv_k | vv_k = t_k } *)
  let lhs_tail_ty =
    let rhs = { Zparsetree.loc = dummy_loc; desc = Zparsetree.Evar (Name t_k) } in
    singleton_left_eq_v_zpt ~left_name:vv_k ~base:base_k
  in

  (* Build RHS predicate: _now with v_i -> vv_i, and binder v -> vv_k *)
  let phi_now_vv =
    let subst_name (nm : string) : string option =
      if String.equal nm "v" then Some vv_k
      else
        match find_index_opt nm bvars with
        | Some i -> Some (List.nth vv_names i)
        | None -> None
    in
    zpt_subst_names phi_now subst_name
  in

  let rhs_tail_ty =
    let open Zparsetree in
    let base_ty =
      { loc = dummy_loc; desc = Etypeconstr (Name (String.lowercase_ascii base_k), []) }
    in
    { loc = dummy_loc; desc = Erefinement ((vv_k, base_ty), phi_now_vv) }
  in

  (* Run the subtyping check *)
  let ok_tail = run_fq ~later:true ("tuple-fby-tail:" ^ vv_k) lhs_tail_ty rhs_tail_ty in
  if not ok_tail then
    failwith "Liquid type error: tuple fby tail check failed (vv_* form)";
  
  (* 8) Install real program variables x_i with the full normalized annotation *)
  List.iteri (fun i xi ->
    let base_i = List.nth bases i in
    let base_ty =
      { Zparsetree.loc = dummy_loc
      ; desc = Zparsetree.Etypeconstr (Name (String.lowercase_ascii base_i), [])
      }
    in
    let ty_i =
      { Zparsetree.loc = dummy_loc
      ; desc = Zparsetree.Erefinement (("v", base_ty), ann_nf)
      }
    in
    add_binding xi ty_i;
  ) xs 


let zls_ref_to_nf_parts (t:Zelus.type_expression)
  : (string * string * Zparsetree.exp) =
  (* returns (binder, base, NF(pred)) *)
  match t.desc with
  | Zelus.Erefinement ((vb, base_ty), pred_zls) ->
      let base =
        match base_ty.desc with
        | Zelus.Etypeconstr (Name b, []) -> b
        | _ -> failwith "Param/ret base must be Etypeconstr(Name,[])"
      in
      let nf = zls_pred_to_nf ~binder:vb pred_zls in
      (* [nf] is over [value_var], so report that as the binder rather than the
         source-declared [vb]. *)
      (value_var, base, nf)
  | _ -> failwith "Expected scalar refinement {v:T | phi}"


(* Added code *)
(* Flatten tuple patterns / tuple actuals so that a function declared with
   [(a, b, c)] has arity 3 both in its signature and at its call sites. *)
let rec pat_leaves (p : Zelus.pattern) : Zelus.pattern list =
  match p.p_desc with
  | Zelus.Etuplepat ps -> List.concat_map pat_leaves ps
  | _ -> [p]

let rec expr_leaves (e : Zelus.exp) : Zelus.exp list =
  match e.e_desc with
  | Zelus.Etuple es -> List.concat_map expr_leaves es
  | _ -> [e]


let param_from_pattern (p:Zelus.pattern) : fun_param option  =
  match p.p_desc with
  | Zelus.Etypeconstraintpat (bp, ann) ->
      let p_name = zelus_var_name_of_pat bp in
      let (vb, base, nf) = zls_ref_to_nf_parts ann in
      Some({ p_name; p_binder = vb; p_base = base; p_nf = nf })
  | _ -> None


  let nf_of_expr_or_alias ~(binder:string) ~(base:string) (e:Zelus.exp) : Zparsetree.exp =
  match rhs_var_name e with
  | Some y -> (
      match find_binding y with
      | Some ty ->
          let (_vb, base_y, nf_y) = refine_parts_of_gamma_ty ty in
          if String.lowercase_ascii base_y <> String.lowercase_ascii base
          then failwith "Base mismatch in argument alias vs. parameter";
          nf_y
      | None ->
          let v_eq = mk_eq (mk_v ()) { desc = vc_gen_expression e; loc = dummy_loc } in
          mk_and v_eq (mk_X (mk_G v_eq))
    )
  | None ->
      let v_eq = mk_eq (mk_v ()) { desc = vc_gen_expression e; loc = dummy_loc } in
      mk_and v_eq (mk_X (mk_G v_eq))

  (* Discharge the callee's preconditions at the call site: for every formal,
     NF(actual) <: NF(formal).  The formal's predicate is first instantiated
     with the actuals, the same substitution [instantiate_fun_ret_nf] applies
     to the return, so that a precondition mentioning another parameter
     (e.g. [g (a) (b : {v:float | v > a})]) is read in the caller's scope.

     Without this the callee is verified under an assumption the caller never
     pays for, which is unsound: [f (a : {v | v >= 100.}) : {v | v >= 100.}]
     applied to [0.] would establish [v >= 100.] for [0.]. *)
  let check_call_args ~(fname:string) (fsig:fun_sig) (args:Zelus.exp list) : unit =
  if List.length fsig.params <> List.length args then
    failwith (Printf.sprintf "Arity mismatch in call to %s" fname);
  let name_map =
    List.map2
      (fun (fp:fun_param) (ea:Zelus.exp) -> (fp.p_name, actual_name_or_ghost ea fp.p_base))
      fsig.params args
  in
  List.iter2
    (fun (fp:fun_param) (ea:Zelus.exp) ->
       let lhs_nf = nf_of_expr_or_alias ~binder:fp.p_binder ~base:fp.p_base ea in
       let rhs_nf = zpt_subst_names fp.p_nf (fun nm -> List.assoc_opt nm name_map) in
       debug (Printf.sprintf "[call-arg] %s.%s LHS: %s"
                fname fp.p_name
                (pp_nf_as_type ~binder:fp.p_binder ~base:fp.p_base lhs_nf));
       debug (Printf.sprintf "[call-arg] %s.%s RHS: %s"
                fname fp.p_name
                (pp_nf_as_type ~binder:fp.p_binder ~base:fp.p_base rhs_nf));
       let ok =
         nf_match_and_check
           ~cid:5
           ~name:(Printf.sprintf "arg:%s.%s" fname fp.p_name)
           ~binder:fp.p_binder
           ~base:fp.p_base
           lhs_nf rhs_nf
       in
       if not ok then
         failwith (Printf.sprintf
           "Liquid type error: in call to %s, argument '%s' violates its annotation"
           fname fp.p_name))
    fsig.params args

let as_desugared_reset (rhs: Zelus.exp) : (Zelus.exp * Zelus.exp) option =
    match rhs.e_desc with
    | Zelus.Eblock (blk, result_exp) ->
        begin match blk.b_body, result_exp.e_desc with
        | [eq_reset], Zelus.Elocal { source = result_name; _ } ->
            begin match eq_reset.eq_desc with
            | Zelus.EQreset ([eq_inner], cond) ->
                begin match eq_inner.eq_desc with
                | Zelus.EQeq (pat, inner_e) ->
                    begin match pat.p_desc with
                    | Zelus.Evarpat pat_name when zident_pretty pat_name = result_name ->
                        Some (inner_e, cond)
                    | _ -> None
                    end
                | _ -> None
                end
            | _ -> None
            end
        | [eq_reset], Zelus.Eglobal { lname = Name result_name } ->
            begin match eq_reset.eq_desc with
            | Zelus.EQreset ([eq_inner], cond) ->
                begin match eq_inner.eq_desc with
                | Zelus.EQeq (pat, inner_e) ->
                    begin match pat.p_desc with
                    | Zelus.Evarpat pat_name when zident_pretty pat_name = result_name ->
                        Some (inner_e, cond)
                    | _ -> None
                    end
                | _ -> None
                end
            | _ -> None
            end
        | _ -> None
        end
    | _ -> None

let synth_nf_of_rhs ~(binder:string) (base_name:string) (rhs:Zelus.exp) = 
      match rhs.e_desc with
      | Zelus.Eop (Zelus.Efby, e1 :: e2 :: []) ->
        let shifted_ghosts = collect_shifted_ghost_names ~shift:1 e2 in
        List.iter
          (fun g -> ensure_named_ghost ~ghost_name:g ~base_name:base_name) shifted_ghosts;
          Some (nf_fby_eq ~binder ~e1 ~e2)
    
      (* Gamma predicates are already over [value_var]; do not rename them by
         their binder field, which holds the program variable's own name. *)
      | Zelus.Elocal { source = y; _ } ->
          begin match find_binding y with
          | Some ty ->
              let (_progvar, _base, pred) = refine_parts_of_gamma_ty ty in
              Some pred
          | None -> None
          end

      | Zelus.Eglobal { lname = Name y } ->
          begin match find_binding y with
          | Some ty ->
              let (_progvar, _base, pred) = refine_parts_of_gamma_ty ty in
              Some pred
          | None -> None
          end
    
      | _ ->
          try
            let v_eq_rhs =
              mk_eq (mk_v ()) { desc = vc_gen_expression rhs; loc = dummy_loc }
            in
            Some (mk_and v_eq_rhs (mk_X (mk_G v_eq_rhs)))
          with _ ->
            None


let synth_var_in_block
    ~(x:string)
    ~(binder:string)
    ~(base_name:string)
    (blk : Zelus.eq list Zelus.block)
  : base_ind =
  match rhs_for_var_in_block x blk with
  | None ->
      failwith ("Automaton mode does not define variable " ^ x)
  | Some rhs ->
      let full_nf =
        match synth_nf_of_rhs ~binder base_name rhs with
        | Some nf -> nf
        | None ->
            failwith ("Could not synthesize RHS of " ^ x ^ " in automaton mode")
      in
      let ann_nf = zpt_pred_to_nf ~binder full_nf in
      let (base_phi, ind_psi) = base_ind_of_nf ann_nf in
      { binder; base_name; base_phi; ind_psi }

let relational_nf_of_block
    ~(x:string)
    ~(binder:string)
    (blk : Zelus.eq list Zelus.block)
  : Zparsetree.exp =
  let assigned = assigned_vars_in_block blk in
  let eq_for_var y =
    match rhs_for_var_in_block y blk with
    | None ->
        failwith ("Automaton mode does not define variable " ^ y)
    | Some rhs ->
        let lhs_name = if String.equal y x then binder else y in
        mk_eq (mk_var lhs_name) { desc = vc_gen_expression rhs; loc = dummy_loc }
  in
  let conj = mk_big_and (List.map eq_for_var assigned) in
  mk_and conj (mk_X (mk_G conj))

let synth_var_in_state_aut
    ~(x:string)
    ~(binder:string)
    ~(base_name:string)
    (sha : Zelus.state_handler_ann)
  : base_ind =
  match rhs_for_var_in_block x sha.sha_handler.s_body with
  | None ->
      failwith ("Automaton mode does not define variable " ^ x)
  | Some _rhs ->
      let full_nf = relational_nf_of_block ~x ~binder sha.sha_handler.s_body in
      let ann_nf_full = zpt_pred_to_nf ~binder full_nf in
      let (base_phi, ind_psi) = base_ind_of_nf ann_nf_full in
      { binder; base_name; base_phi; ind_psi }

let ordered_escape_guards_aut (escs : Zelus.escape list)
  : (Zelus.escape * Zparsetree.exp) list * Zparsetree.exp =
  let rec go prev_negs acc rest =
    match rest with
    | [] ->
        (List.rev acc, mk_big_and prev_negs)
    | esc :: tl ->
        let g =
          match cond_of_escape esc with
          | Some guard_zls -> zpt_of_cond guard_zls
          | None -> failwith "Automaton checker: only Econdexp guards are supported for now"
        in
        let active = mk_and (mk_big_and prev_negs) g in
        go (prev_negs @ [mk_paren (mk_not g)]) ((esc, active) :: acc) tl
  in
  go [] [] escs

(* Source-state CONSTANT facts, shifted to [last_].

   For an inductive-step disjunct whose source state is [sha], every variable
   that [sha] assigns a *literal constant* (e.g. [lg = false], [ww = true]) had
   that value at the previous instant. So [last_lg = false], [last_ww = true],
   ... are sound hypotheses — the exact same justification as the [last_mode =
   sha] pin, generalized to ordinary variables.

   This is what lets a mode-free BOOLEAN annotation stand in for [mode = M]: an
   annotation like [(not lg) ==> vel > c] shifts to [(not last_lg) ==>
   last_vel > c] on [last_vel], and this fact supplies the [last_lg = false]
   needed to fire it in the source state's disjunct. Restricted to constant
   assignments (non-constant rhs like [vel = last vel + a*dt] would reference
   [last_last_*], which is neither available nor useful). *)
let source_state_const_facts
    ~(refvars : string list)
    (sha : Zelus.state_handler_ann)
  : Zparsetree.exp =
  let blk = sha.sha_handler.s_body in
  let assigned = assigned_vars_in_block blk in
  let facts =
    List.filter_map
      (fun y ->
        if not (List.mem y refvars) then None
        else
          match rhs_for_var_in_block y blk with
          | Some rhs ->
              (match vc_gen_expression rhs with
               | (Zparsetree.Econst _) as c ->
                   Some (mk_eq (mk_var ("last_" ^ y))
                           { desc = c; loc = dummy_loc })
               | _ -> None)
          | None -> None)
      assigned
  in
  mk_big_and facts

let automaton_var_nf_aut
    ~(x:string)
    ~(binder:string)
    ~(base_name:string)
    ~(first_state:string)
    ~(refvars:string list)
    (states : Zelus.state_handler_ann list)
  : Zparsetree.exp =
  let mode_last = "last_mode" in
  let mode_now  = "mode" in
  let eq_name a b = mk_eq (mk_var a) (mk_var b) in
  let mode_names = all_mode_names_aut states in
            List.iteri ensure_mode_symbol mode_names;
            ensure_mode_var ~varname:"mode" ~modes:mode_names;
            ensure_mode_var ~varname:"last_mode" ~modes:mode_names;

  let synth_of_state_name st_name =
    let sha = find_state_by_name_aut states st_name in
    synth_var_in_state_aut ~x ~binder ~base_name sha
  in

  let clause_now_of_state (sha : Zelus.state_handler_ann) =
    let st = sha.sha_handler in
    let st_name = state_name_of_pat st.s_state in
    let cur = synth_var_in_state_aut ~x ~binder ~base_name sha in
    let (leave_cases, stay_guard) = ordered_escape_guards_aut st.s_trans in

    let leave_preds =
      List.map
        (fun ((esc, active_g) : Zelus.escape * Zparsetree.exp) ->
          let dst_name = state_name_of_stateexp esc.e_next_state in
          let dst = synth_of_state_name dst_name in
          mk_big_and
          [
            (* exclusive_mode_fact mode_last st_name mode_names; *)
            active_g
            ; rename_var_in_exp dst.binder binder dst.base_phi
            (* ; exclusive_mode_fact mode_last dst_name mode_names *)
            ])
        leave_cases
    in

    let stay_pred =
      mk_big_and
        [ 
          (* exclusive_mode_fact mode_last st_name mode_names; *)
         stay_guard
        ; rename_var_in_exp cur.binder binder cur.base_phi
        (* ; exclusive_mode_fact mode_now st_name mode_names *)
        ]
    in
    mk_big_or (stay_pred :: leave_preds)
  in

  let clause_ind_of_state (sha : Zelus.state_handler_ann) =
    let st = sha.sha_handler in
    let st_name = state_name_of_pat st.s_state in
    let cur = synth_var_in_state_aut ~x ~binder ~base_name sha in
    (* Constant assignments of the SOURCE state, valid as [last_] facts (see
       [source_state_const_facts]). These generalize the [last_mode] pin to
       ordinary variables, enabling mode-free boolean annotations. *)
    let src_const_facts = source_state_const_facts ~refvars sha in
    let (leave_cases, stay_guard) = ordered_escape_guards_aut st.s_trans in

    let leave_preds =
      List.map
        (fun ((esc, active_g) : Zelus.escape * Zparsetree.exp) ->
          let dst_name = state_name_of_stateexp esc.e_next_state in
          let dst = synth_of_state_name dst_name in
          mk_big_and
            [
              exclusive_mode_fact mode_last st_name mode_names
            ; src_const_facts
            ; active_g
            ; rename_var_in_exp dst.binder binder dst.base_phi
            ; exclusive_mode_fact mode_now dst_name mode_names
            ])
        leave_cases
    in

    let stay_pred =
      mk_big_and
        [
          exclusive_mode_fact mode_last st_name mode_names
        ; src_const_facts
        ; stay_guard
        ; rename_var_in_exp cur.binder binder cur.ind_psi
        ; exclusive_mode_fact mode_now st_name mode_names
        ]
    in
    mk_big_or (stay_pred :: leave_preds)
  in

  let phi_now = mk_big_or (List.map clause_now_of_state states) in
  let psi_ind = mk_big_or (List.map clause_ind_of_state states) in
  mk_and phi_now (mk_X (mk_G psi_ind))

let preload_refenv_vars_aut (vars : (string * Zelus.type_expression) list) : unit =
  List.iter
    (fun (x, ty_ann_zelus) ->
      let ty_ann_zpt = to_zpt_refine_canon ty_ann_zelus in
      (* Bind by INVARIANT only (strip first-value head) — see
         [invariant_only_type]: the head is a t=0-only fact and must not stand
         as an environment hypothesis across inductive-step queries. *)
      add_binding x (invariant_only_type ty_ann_zpt))
    vars

(* ===================== [init] / [last] in a plain [let rec] ================ *)


(* The sound environment fact for the ghost [last_y] at every instant t>=1.

   [y]'s declared NF is [phi && nxt(globally psi)]: [phi] is [y]'s value at the
   FIRST instant only, [psi] its invariant at every t>=1.  Since
   [last_y(t) = y(t-1)], at t=1 the ghost holds [y(0)], which satisfies [phi]
   and NOT necessarily [psi]; only from t=2 on does it satisfy [psi].  So
   [phi || psi] is the strongest fact valid at every t>=1, and unlike [psi]
   alone it needs no extra base check to be sound.  When the annotation is
   written [globally(P)] we have [phi = psi = P] and this collapses to [P],
   so the common case loses no precision.

   Taking [psi] alone would be unsound at t=1; taking [phi] alone would be
   unsound from t=2 on. *)
let last_ghost_pred_of_ann_nf (ann_nf : Zparsetree.exp) : Zparsetree.exp =
  (* [mk_paren] is an [Eapp] on an empty-named var, so two structurally equal
     predicates can still print differently.  Compare them stripped, or the
     [globally(P)] case emits a pointless [P || P] that costs solver time on
     the nonlinear queries. *)
  let rec strip_parens (e : Zparsetree.exp) : Zparsetree.exp =
    match e.desc with
    | Zparsetree.Eapp (_, { desc = Zparsetree.Evar (Name ""); _ }, [inner]) ->
        strip_parens inner
    | Zparsetree.Eapp (ai, f, args) ->
        { e with desc =
            Zparsetree.Eapp (ai, strip_parens f, List.map strip_parens args) }
    | Zparsetree.Etuple es ->
        { e with desc = Zparsetree.Etuple (List.map strip_parens es) }
    | _ -> e
  in
  let (phi, psi) = base_ind_of_nf ann_nf in
  let same =
    String.equal
      (Pprint.string_of_expr (strip_parens phi))
      (Pprint.string_of_expr (strip_parens psi))
  in
  if same then psi else mk_or (mk_paren phi) (mk_paren psi)

(* Install [last_y] from [y]'s DECLARED annotation, independently of where
   [y]'s own equation sits in the block.

   [locals] is the block's own variables.  Only those shift one step into the
   past: [y]'s invariant may relate [y] to another local at the same instant
   (p.zls has [xk1 = xk +. ...]), and the corresponding fact about [last_y]
   relates it to [last_&lt;that local&gt;].  Global constants must NOT be shifted —
   [kp], [r], [dt] mean the same at every instant, and rewriting them to
   [last_kp] etc. only manufactures free variables that make fixpoint die. *)
let install_block_last_ghost
      ~(locals : string list)
      (y : string) (ty_ann_zelus : Zelus.type_expression)
  : unit =
  let ghost_name = "last_" ^ y in
  match find_binding ghost_name with
  | Some _ -> ()
  | None ->
      let ty_zpt = to_zpt_refine_canon ty_ann_zelus in
      (match ty_zpt.desc with
       | Zparsetree.Erefinement ((vb, base_ty), pred) ->
           let base_name =
             match base_ty.desc with
             | Zparsetree.Etypeconstr (Name b, []) -> b
             | _ -> failwith "Block last-preload: base must be Etypeconstr(Name,[])"
           in
           let ann_nf = zpt_pred_to_nf ~binder:vb pred in
           let psi = last_ghost_pred_of_ann_nf ann_nf in
           let psi =
             shift_current_vars_to_last_in_exp
               ~shiftable_vars:(Some locals) ~binder:value_var psi
           in
           ensure_unbound_last_vars_declared psi;
           add_binding ghost_name (mk_refine value_var base_name psi)
       | _ -> ()  (* labeled-tuple refinements: scalar path only *))

(* Pre-pass over a [let rec] block, run before any of its equations is checked.

   A [rec] block is unordered: the scheduler sorts by data dependency and
   [last y] reads are placed after [init y] and before [y]'s own equation,
   which is exactly how [last] breaks a feedback cycle.  So [last y] routinely
   occurs in an equation processed BEFORE [y] is bound in gamma, and the gamma
   lookup in [ensure_last_of_bound_var] comes back empty, leaving [last_y] as
   a free variable that makes Liquid Fixpoint die rather than answer.  Seeding
   the ghosts from the DECLARED annotations up front removes the ordering
   assumption, the same way [preload_last_vars_aut] does for an automaton's
   [refenv]. *)
let preload_block_lasts (eqs : Zelus.eq list) : unit =
  (* 1) Record every [init x = e] first, so that a [last x] read by an earlier
        equation can still find it. *)
  List.iter
    (fun (eq : Zelus.eq) ->
       match eq.eq_desc with
       | EQinit (id, e) ->
           Hashtbl.replace init_table (zident_pretty id) e;
           Hashtbl.replace hybrid_init_table id.Zident.num e
       | _ -> ())
    eqs;
  (* 2) Declared annotations of the block's annotated locals. *)
  let decls =
    List.filter_map
      (fun (eq : Zelus.eq) ->
         match eq.eq_desc with
         | EQeq (pat, _) ->
             (match pat.p_desc with
              | Zelus.Etypeconstraintpat (bp, ann) ->
                  (match bp.p_desc with
                   | Zelus.Evarpat id -> Some (zident_pretty id, ann)
                   | _ -> None)
              | _ -> None)
         | _ -> None)
      eqs
  in
  (* 2b) [last] is an equation-level operator, not part of the refinement
         language.  A refinement is a predicate on a variable's own value; the
         way to relate it to a previous value is to write the [last] in the
         EQUATION and let that variable carry its own refinement.  Allowing it
         here would silently introduce a [last_y] symbol into a predicate that
         nothing declares.  Rejected explicitly so the error names the fix
         rather than surfacing as a solver crash about a free variable. *)
  List.iter
    (fun (y, (ann : Zelus.type_expression)) ->
       match ann.desc with
       | Zelus.Erefinement (_, pred) ->
           (match collect_last_vars pred with
            | [] -> ()
            | z :: _ ->
                failwith
                  (Printf.sprintf
                     "Liquid type error: the refinement of '%s' uses 'last %s'. \
                      'last' is not part of the refinement language; write it in the \
                      equation instead (e.g. '%s = last %s') and give '%s' a \
                      refinement over its own value" y z y z z))
       | _ -> ())
    decls;
  (* 3) [last y] read by an ANNOTATED equation must have an [init y]: that
        equation carries a proof obligation, and discharging it at t=0 needs a
        value for [last y].  An unannotated equation generates no constraint
        (its RHS is treated as opaque precisely because it mentions [last]), so
        it needs neither a ghost nor an [init] — [let rec i = 0 -> 1 + last i]
        with no refinement stays legal. *)
  let lasts =
    List.fold_left
      (fun acc (eq : Zelus.eq) ->
         match eq.eq_desc with
         | EQeq (pat, rhs) ->
             (match pat.p_desc with
              | Zelus.Etypeconstraintpat (_, _) -> collect_last_vars rhs @ acc
              | _ -> acc)
         | _ -> acc)
      [] eqs
    |> List.sort_uniq String.compare
  in
  List.iter
    (fun y ->
       if not (Hashtbl.mem init_table y) then
         failwith
           (Printf.sprintf
              "Liquid type error: 'last %s' is used in this block but there is no \
               'init %s = ...' to give its value at the first instant" y y))
    lasts;

  (* 3b) An [x = e1 fby e2] tail ALSO needs [last_z] ghosts, for every plain
        variable [z] of [e2] — [nf_fby_eq] builds the tail by shifting [e2] one
        instant into the past, so [z] becomes [last_z] even though the source
        contains no [last] node at all.  The existing
        [ensure_last_of_bound_var (collect_plain_vars e2)] in the fby arm is a
        gamma lookup, so it silently no-ops when [z]'s own equation comes later
        in the block ([prev = 0 fby ex] with [ex] defined below it), leaving
        [last_z] free and crashing the solver.  Seed those here as well.

        No [init] is required for these: the fby's own head [e1] supplies the
        first instant, so there is nothing to look up at t=0. *)
  let fby_tail_lasts =
    List.fold_left
      (fun acc (eq : Zelus.eq) ->
         match eq.eq_desc with
         | EQeq (pat, rhs) ->
             (match pat.p_desc, rhs.e_desc with
              | Zelus.Etypeconstraintpat (_, _), Zelus.Eop (Zelus.Efby, [_e1; e2]) ->
                  collect_plain_vars e2 @ acc
              | _ -> acc)
         | _ -> acc)
      [] eqs
    |> List.sort_uniq String.compare
  in
  (* 4) Install a ghost ONLY for the variables actually read through [last],
        then close over whatever further [last_z] their facts name.

        Installing one for every annotated local instead would poison blocks
        that never mention [last]: a ghost's predicate may refer to names that
        are not block locals (a function parameter, say), those are not shifted
        into the past, and the resulting fact can contradict the variable's own
        refinement.  An inconsistent environment makes every query vacuously
        "safe", which is exactly how a false invariant slips through. *)
  let locals = List.map fst decls in
  let seen : (string, unit) Hashtbl.t = Hashtbl.create 8 in
  let rec install_needed (y : string) : unit =
    if Hashtbl.mem seen y then ()
    else begin
      Hashtbl.replace seen y ();
      match List.assoc_opt y decls with
      | None -> ()  (* unannotated local: left to [ensure_last_of_bound_var] *)
      | Some ann ->
          install_block_last_ghost ~locals y ann;
          (* [y]'s invariant may relate it to another local at the same
             instant, so the ghost's fact names that local's past value; that
             name has to be declared too, or fixpoint sees a free variable. *)
          (match find_binding ("last_" ^ y) with
           | None -> ()
           | Some ty ->
               let (_vb, _base, pred) = refine_parts_of_gamma_ty ty in
               List.iter
                 (fun nm ->
                    if String.length nm >= 5 && String.sub nm 0 5 = "last_" then
                      let z = String.sub nm 5 (String.length nm - 5) in
                      if List.mem_assoc z decls then install_needed z)
                 (collect_last_vars_zpt pred []))
    end
  in
  List.iter install_needed (List.sort_uniq String.compare (lasts @ fby_tail_lasts))

let process_scalar_eq base_pat ty_ann_zelus rhs =
    (* debug "Processing let eq with annotation";
    (match as_desugared_reset rhs with
    | Some _ ->
        debug "[NF:synth lhs] skipping direct debug_nf_synth_lhs for reset-desugared Eblock"
    | None ->
        debug_nf_synth_lhs rhs); *)
      
    (* Bound variable name *)
    let x =
      match base_pat.p_desc with
      | Evarpat id -> zident_pretty id
      | _ -> failwith "Let pattern must be a variable with a refinement annotation"
    in
  
    (* Annotation as ZPT.  [declared_binder] is what the source wrote; every
       check below runs over the canonical [value_var] (see [canon_declared_pred]),
       so [ret_binder] is pinned to it. *)
    let ty_ann_zpt = to_zpt_type ty_ann_zelus in
    let (declared_binder, base_ty, pred_zpt) =
      match ty_ann_zpt.desc with
      | Zparsetree.Erefinement ((vb, base_ty), pred) -> (vb, base_ty, pred)
      | _ -> failwith "Expected refinement type on let-bound pattern"
    in
    let ret_binder = value_var in

    (* For logging, show NF of the declared predicate *)
    (match ty_ann_zelus.desc with
     | Zelus.Erefinement ((_v, _base_ty), pred_exp) -> debug_nf "let" ~binder:_v pred_exp
     | Zelus.Erefinementlabeledtuple _ -> ()
     | _ -> ());
  
    (* Base sort name *)
    let base_name =
      match base_ty.desc with
      | Zparsetree.Etypeconstr (Name b, []) -> b
      | _ -> failwith "Refinement base must be Etypeconstr(Name,[])"
    in

    (* Any [last y] occurring directly in the RHS must have its ghost
       [last_y] registered in gamma before the fixpoint query below is
       built. Otherwise [last_y] shows up as an unbound free variable in
       the generated .fq encoding and the Liquid Fixpoint solver crashes
       instead of verifying (or rejecting) the annotation. The FBY and
       T-RESET arms below already register the [last_*] ghosts they need;
       this covers every other shape (ITE, calls, plain synthesis). *)
    List.iter ensure_last_of_bound_var (collect_last_vars rhs);

    (* Every check below passes [~last_t0:true]: the "now" part of an
       equation's own check is its t=0 obligation, which must see [last y] as
       [init y] — even when the RHS reaches [last y] only through another
       variable's fact (see the "now" part of [nf_match_and_check]). *)

    (* {v | true} fast-path *)
    (match pred_zpt.desc with
     | Zparsetree.Econst (Ebool true) ->
         add_binding x ty_ann_zpt
     | _ ->
       (* Normalize the annotation predicate once, for reuse *)
       let ann_pred_zls =
         match ty_ann_zelus.desc with
         | Zelus.Erefinement ((_vb, _base), p) -> p
         | _ -> failwith "Expected refinement type on let-bound pattern"
       in
       let ann_nf = zls_pred_to_nf ~binder:declared_binder ann_pred_zls in

       (* --- Alias fast-path (applies to any RHS shape): if rhs is a known var, compare (rhs) sub Ann(x) in NF. *)
       let rhs_bound_ty_opt =
         match rhs.e_desc with
         | Zelus.Elocal  { source = y }      -> find_binding y
         | Zelus.Eglobal { lname = Name y }  -> find_binding y
         | _ -> None
       in
       (match rhs_bound_ty_opt with
        | Some rhs_ty ->
          let (_vb_rhs, rhs_base, rhs_nf) = refine_parts_of_gamma_ty rhs_ty in
            if String.lowercase_ascii rhs_base <> String.lowercase_ascii base_name then
              failwith "Base mismatch between RHS variable and annotation";
            let ok =
              nf_match_and_check
                ~last_t0:true ~cid:5 ~name:("alias:" ^ x) ~binder:ret_binder ~base:base_name
                rhs_nf ann_nf
            in
            if ok then (
              (* Store normalized annotation for canonical (x) *)
              let base_ty' =
                mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base_name), []))
              in
              let rhs_ty' =
                { desc = Zparsetree.Erefinement ((ret_binder, base_ty'), ann_nf)
                ; loc  = dummy_loc
                }
              in
              add_binding x rhs_ty'
            ) else
              failwith (Printf.sprintf "Liquid type error: alias %s does not satisfy its annotation" x)
  
        | None -> match as_desugared_reset rhs with
          | Some (inner_e, cond) ->
              debug "[RESET] matched desugared reset block";
              (let inner_nf =
                match synth_nf_of_rhs ~binder:ret_binder base_name inner_e with
                | Some nf -> nf
                | None ->
                    failwith
                      "T-RESET: could not synthesize normalized type for inner expression"
              in
        
              let lhs_nf = nf_reset_of_nf ~binder:ret_binder ~cond inner_nf in
              let lasts_in_cond = collect_last_vars cond in
              List.iter (fun nm -> ensure_last_ghost ~x_name:nm ~base_name:base_name) lasts_in_cond;
        
              (* debug (Printf.sprintf "[NF:let LHS reset] %s"
                       (pp_nf_as_type ~binder:ret_binder ~base:base_name lhs_nf));
              debug (Printf.sprintf "[NF:let RHS ann NF] %s"
                       (pp_nf_as_type ~binder:ret_binder ~base:base_name ann_nf)); *)
        
              let ok =
                nf_match_and_check
                  ~last_t0:true ~cid:5 ~name:x ~binder:ret_binder ~base:base_name
                  lhs_nf ann_nf
              in
        
              if ok then
                let base_ty' =
                  mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base_name), []))
                in
                let rhs_ty' =
                  { desc = Zparsetree.Erefinement ((ret_binder, base_ty'), ann_nf)
                  ; loc  = dummy_loc
                  }
                in
                add_binding x rhs_ty'
              else
                failwith
                  (Printf.sprintf
                     "Liquid type error: let-bound %s (RESET) violates its annotation" x))
          | None -> match rhs.e_desc with
            (* FBY case: use NF rule v = e1 && X(G(M(v = e2))) *)
            | Zelus.Eop (Zelus.Efby, e1 :: e2 :: []) ->
              if expr_mentions x e2 then begin
                (* Extract the Zelus predicate from the annotation *)
                let ann_pred_zls =
                  match ty_ann_zelus.desc with
                  | Zelus.Erefinement ((_vb, _base), p) -> p
                  | _ -> failwith "Expected refinement type on let-bound pattern"
                in
                match ann_pred_zls.e_desc with
                  | Zelus.Econst (Ebool true) ->
                      add_binding x ty_ann_zpt
                  | _ ->
                process_let_rec_fby
                  ~x
                  ~ret_binder
                  ~base_name
                  ~ann_nf
                  e1 e2
              end else begin
                ensure_last_from_annotation
                  ~source_name:x
                  ~base_name
                  ~binder:ret_binder
                  ~ann_nf
                  ~shiftable_vars:None;
          
                List.iter ensure_last_of_bound_var (collect_plain_vars e2);
                let lhs_nf = nf_fby_eq ~binder:ret_binder ~e1 ~e2 in
                (* debug (Printf.sprintf "[NF:let LHS fby] %s"
                        (pp_nf_as_type ~binder:ret_binder ~base:base_name lhs_nf));
                debug (Printf.sprintf "[NF:let RHS ann NF] %s"
                        (pp_nf_as_type ~binder:ret_binder ~base:base_name ann_nf)); *)
                let ok =
                  nf_match_and_check
                    ~last_t0:true ~cid:5 ~name:x ~binder:ret_binder ~base:base_name
                    lhs_nf ann_nf
                in
                if ok then
                  let base_ty' =
                    mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base_name), []))
                  in
                  let rhs_ty' =
                    { desc = Zparsetree.Erefinement ((ret_binder, base_ty'), ann_nf)
                    ; loc  = dummy_loc
                    }
                  in
                  add_binding x rhs_ty'
                else
                  failwith (Printf.sprintf "Liquid type error: let-bound %s (FBY) violates its annotation" x) end
    
            (* ITE case: guard-first NF checker (both branches guarded, then NF) *)
            | Zelus.Eop (Zelus.Eifthenelse, i :: t_then :: t_else :: []) ->
                let ok =
                  ite_check_via_nf
                    ~last_t0:true
                    ~name:x ~binder:ret_binder ~base:base_name
                    ~ann_nf ~cond:i ~t_then ~t_else
                in
                if ok then
                  let base_ty' =
                    mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base_name), []))
                  in
                  let rhs_ty' =
                    { desc = Zparsetree.Erefinement ((ret_binder, base_ty'), ann_nf)
                    ; loc  = dummy_loc
                    }
                  in
                  add_binding x rhs_ty'
                else
                  failwith (Printf.sprintf "Liquid type error: let-bound %s (ITE) violates its annotation" x)
            (* USER FUNCTION CALL.  Guarded on [applied_user_fun_name] so that
               operator applications ([x + 6] is an ordinary [Eapp] on
               [Stdlib.+], not an [Eop]) fall through to the default arm below,
               where [vc_gen_expression] renders them into the predicate and
               fixpoint interprets them natively — the same route the top-level,
               ITE, fby, automaton and return paths already take. *)
            | Zelus.Eapp (_ai, fexp, args)
                when applied_user_fun_name fexp <> None ->
              let fname = Option.get (applied_user_fun_name fexp) in
              let fsig =
                match Hashtbl.find_opt fun_sigs fname with
                | Some s -> s
                | None ->
                    failwith
                      (Printf.sprintf
                         "No refinement signature recorded for function %s: it must be \
                          declared in this file with refinement-annotated arguments \
                          and return type before it can be called here" fname)
              in

              (* Added code *)
              let args = List.concat_map expr_leaves args in
              (* 1) Discharge the callee's preconditions against the actuals *)
              check_call_args ~fname fsig args;

              (* 2) Callee return NF instantiated with actuals (a -> b/c/ghost) *)
              let callee_ret_nf = instantiate_fun_ret_nf fsig args in

              (* 3) Caller annotation NF, canonicalized to [value_var] *)
              let (ret_binder, ret_base_name, caller_ann_nf) =
                match (to_zpt_type ty_ann_zelus).desc with
                | Zparsetree.Erefinement ((vb, base_ty), pred) ->
                    let base =
                      match base_ty.desc with
                      | Zparsetree.Etypeconstr (Name b, []) -> b
                      | _ -> failwith "Call-site annotation base must be Etypeconstr(Name,[])"
                    in
                    ( value_var
                    , base
                    , canon_declared_pred ~declared:vb (zpt_pred_to_nf ~binder:vb pred) )
                | _ -> failwith "Expected refinement on call-site binding"
              in

              (* 4) Rewrite caller ann free occurrences of param names to actuals too *)
              let caller_ann_nf' = rewrite_caller_ann_with_actuals fsig args caller_ann_nf in
            
              (* 5) Subtyping: (callee_ret_nf  caller_ann_nf') in NF *)
              let ok =
                nf_match_and_check
                  ~last_t0:true ~cid:5 ~name:(fname ^ ":call-ret")
                  ~binder:ret_binder ~base:ret_base_name
                  callee_ret_nf caller_ann_nf'
              in
              if not ok then
                failwith ("Liquid type error: call to " ^ fname ^ " does not satisfy the declared type")
              else
                (* Record y with the normalized, rewritten caller annotation *)
                let base_ty' =
                  mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii ret_base_name), []))
                in
                add_binding x { loc = dummy_loc
                              ; desc = Zparsetree.Erefinement ((ret_binder, base_ty'), caller_ann_nf') }
            
            (* Default: synthesize v=rhs && X(G(v=rhs)) and match against ann NF.
               Also reached by operator applications and by calls to functions
               with no recorded signature. *)
            | _ ->
              (* [ann_nf] from the enclosing scope is already the canonical NF
                 of this same annotation. *)

              (match rhs_var_name rhs with
              | Some y -> (
                  match find_binding y with
                  | Some rhs_ty ->
                      (* let (_vb_rhs, rhs_base, rhs_nf) = env_refine_nf_of_type rhs_ty in *)
                      let (_vb_rhs, rhs_base, rhs_nf) = refine_parts_of_gamma_ty rhs_ty in
                      (* if String.lowercase_ascii rhs_base <> String.lowercase_ascii base_name then
                        failwith "Base mismatch between RHS variable and annotation"; *)
                      let ok =
                        nf_match_and_check
                          ~last_t0:true ~cid:5 ~name:("alias:" ^ x) ~binder:ret_binder ~base:base_name
                          rhs_nf ann_nf
                      in
                      if ok then
                        (* Store normalized annotation for x *)
                        let base_ty =
                          mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base_name), []))
                        in
                        let rhs_ty_zpt =
                          { desc = Zparsetree.Erefinement ((ret_binder, base_ty), ann_nf)
                          ; loc  = dummy_loc }
                        in
                        add_binding x rhs_ty_zpt
                      else
                        failwith (Printf.sprintf "Liquid type error: alias %s does not satisfy its annotation" x)
                  | None ->
                      (* Not found in  -> fall back to synthesizing v=rhs && X(G(v=rhs)) *)
                      let v_eq_rhs = mk_eq (mk_v ()) { desc = vc_gen_expression rhs; loc = dummy_loc } in
                      let lhs_nf   = mk_and v_eq_rhs (mk_X (mk_G v_eq_rhs)) in
                      let ok_nf =
                        nf_match_and_check
                          ~last_t0:true ~cid:5 ~name:x ~binder:ret_binder ~base:base_name
                          lhs_nf ann_nf
                      in
                      let rhs_ty_zpt =
                        { desc = Zparsetree.Erefinement ((ret_binder, base_ty), ann_nf)
                        ; loc  = dummy_loc }
                      in
                      if ok_nf then add_binding x rhs_ty_zpt
                      else failwith (Printf.sprintf "Liquid type error: let-bound %s does not satisfy its annotation" x)
                )
              | None ->
                  (* RHS is not a plain variable -> original synthesized NF check.
                     This is the arm [x = last y] reaches, since [last y] is an
                     [Elast] node and not a plain variable reference. *)
                  let v_eq_rhs = mk_eq (mk_v ()) { desc = vc_gen_expression rhs; loc = dummy_loc } in
                  let lhs_nf   = mk_and v_eq_rhs (mk_X (mk_G v_eq_rhs)) in
                  let ok_nf =
                        nf_match_and_check
                          ~last_t0:true ~cid:5 ~name:x ~binder:ret_binder ~base:base_name
                          lhs_nf ann_nf
                      in
                  let rhs_ty_zpt =
                    { desc = Zparsetree.Erefinement ((ret_binder, base_ty), ann_nf)
                    ; loc  = dummy_loc }
                  in
                  if ok_nf then add_binding x rhs_ty_zpt
                  else failwith (Printf.sprintf "Liquid type error: let-bound %s does not satisfy its annotation" x)
              )
        )
      )
  
    
let nf_last_of_x ~(binder:string) ~(x_name:string) ~(e_init:Zelus.exp) : Zparsetree.exp =
  let v_eq_init = mk_eq (mk_v ()) { desc = vc_gen_expression e_init; loc = dummy_loc } in
  let v_eq_x    = mk_eq (mk_v ()) (mk_var x_name) in
  zpt_pred_to_nf ~binder (mk_and v_eq_init (mk_X (mk_G (v_eq_init))))

(* Find the declared refinement for a variable in a refinement environment *)
let find_decl_in_ref_env (name:string)
                         (ref_env:(string * Zelus.type_expression) list)
  : Zelus.type_expression option =
  let rec go = function
    | [] -> None
    | (n, ty)::tl -> if String.equal n name then Some ty else go tl
  in go ref_env


let typecheck_last_x_against_init_env
   ~(x_name:string)
   ~(ref_env:(string * Zelus.type_expression) list)
 : unit =
 (* fetch init x *)
 let e_init =
   match Hashtbl.find_opt init_table x_name with
   | Some e -> e
   | None ->
       failwith (Printf.sprintf "Automaton: missing 'init %s = ...' for last %s" x_name x_name)
 in

 let last_name = "last_" ^ x_name in
 let ty_decl =
   match find_decl_in_ref_env last_name ref_env with
   | Some ty -> ty
   | None ->
       failwith (Printf.sprintf "Automaton: initial env lacks a declaration for '%s'" last_name)
 in

 match ty_decl.Zelus.desc with
 | Zelus.Erefinement ((vb_decl, base_ty), pred_decl_zls) ->
     let base_decl =
       match base_ty.desc with
       | Zelus.Etypeconstr (Name b, []) -> b
       | _ -> failwith "Return base is not Etypeconstr(Name,[])"
     in
     (* LHS NF for (init x) fby x *)
     let lhs_nf = nf_last_of_x ~binder:vb_decl ~x_name ~e_init in
     let rhs_nf = zls_pred_to_nf ~binder:vb_decl pred_decl_zls in
     let ok =
       nf_match_and_check
         ~cid:5
         ~name:(last_name ^ ":init-check")
         ~binder:vb_decl
         ~base:base_decl
         lhs_nf rhs_nf
     in
     if not ok then
       failwith (Printf.sprintf
         "Liquid type error: (%s) violates its initial refinement" last_name);
     (* install normalized predicate for last_x *)
     let base_ty' =
       mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base_decl), []))
     in
     let rhs_ty =
       { desc = Zparsetree.Erefinement ((vb_decl, base_ty'), rhs_nf)
       ; loc  = dummy_loc
       }
     in
     add_binding last_name rhs_ty

 | Zelus.Erefinementlabeledtuple (_fields, _phi) ->
     (* This ‘last_x’ is typed by a labeled-tuple refinement. We don’t try to
        project scalar constraints here; rely on the tuple-head check that
        verifies all components together. *)
     ()

 | _ ->
     failwith "Automaton: expected a refinement type for last_x in the initial env"
     let find_tuple_decl_in_env
     (re : (string * Zelus.type_expression) list)
     (names : string list)
   : Zelus.type_expression option =
   let label =
     "(" ^ String.concat "," (List.map (fun s -> "last_" ^ s) names) ^ ")"
   in
   match List.find_opt (fun (nm, _) -> String.equal nm label) re with
   | Some (_, ty) -> Some ty
   | None -> None
 
 (* Extract the shared labeled-tuple refinement {(v1:T1)*... | phi} from any last_<name>. *)
 let tuple_refine_from_last_or_fail
     (re : (string * Zelus.type_expression) list)
     (names : string list)
   : (string list * string list * Zparsetree.exp) =
   let pick name =
     match find_decl_in_ref_env ("last_" ^ name) re with
     | Some ty -> to_zpt_type ty
     | None ->
         failwith (Printf.sprintf "Automaton:init: missing declaration for 'last_%s'" name)
   in
   (* Take the first as the canonical shape *)
   let ann1 = pick (List.hd names) in
   let (bvars1, bases1, phi1) =
     match ann1.desc with
     | Zparsetree.Erefinementlabeledtuple (fields, phi) ->
         let bvars = List.map fst fields in
         let bases =
           List.map (fun (_n, t) ->
             match t.desc with
             | Zparsetree.Etypeconstr (Name b, []) -> b
             | _ -> failwith "Automaton:init: tuple component base must be Name([])")
             fields
         in
         (bvars, bases, phi)
     | _ ->
         failwith "Automaton:init: last_* entries must have a labeled-tuple refinement"
   in
   (* Verify others share the same labeled-tuple shape *)
   List.iter (fun nm ->
     let ann = pick nm in
     match ann.desc with
     | Zparsetree.Erefinementlabeledtuple (fields, _phi) ->
         let bvars = List.map fst fields in
         if bvars <> bvars1 then
           failwith "Automaton:init: inconsistent labeled-tuple shapes among last_*"
     | _ ->
         failwith "Automaton:init: last_* entries must have a labeled-tuple refinement"
   ) (List.tl names);
   (bvars1, bases1, phi1)
 
let install_tuple_component_ghosts ~(bvars:string list) ~(bases:string list) (es: Zelus.exp list)
  : unit =
  List.iteri (fun i ei ->
    let bi   = List.nth bvars i in
    let base = List.nth bases i in
    let ei_z = { Zparsetree.desc = vc_gen_expression ei; loc = dummy_loc } in
    let ty_i = singleton_with ~binder:bi ei_z base in
    add_binding bi ty_i
  ) es
  

let rhs_for_var_in_block (x:string) (blk : Zelus.eq list Zelus.block) =
  let rec find_in_eqs = function
    | [] -> None
    | eq::tl ->
      (match eq.eq_desc with
       | EQeq (pat, rhs) ->
           (match pat.p_desc with
            | Etypeconstraintpat (bp, _ann) ->
                (* pattern is annotated: base must be a variable to match x *)
                (match bp.p_desc with
                 | Evarpat id when String.equal (zident_pretty id) x -> Some rhs
                 | _ -> find_in_eqs tl)
            | Evarpat id when String.equal (zident_pretty id) x -> Some rhs
            | _ -> find_in_eqs tl)
       | _ -> find_in_eqs tl)
  in
  find_in_eqs blk.b_body

(* Unwrap a state handler’s optional refenv into a list, or [] *)
let refenv_list_of_state (sha : Zelus.state_handler_ann) : (string * Zelus.type_expression) list =
  match sha.sha_refenv with
  | None -> []
  | Some { desc = Zelus.Erefenv lst; _ } -> lst


(* binder-aware equality:  binder = rhs_zls *)
let zpt_eq_binder_rhs ~(binder:string) (rhs_zls:Zelus.exp) : Zparsetree.exp =
  mk_eq (mk_var binder) { desc = vc_gen_expression rhs_zls; loc = dummy_loc }

(* tail-only NF for fby tails with the correct binder *)
let nf_eq_binder_rhs_fby_tail ~(binder:string) (e2: Zelus.exp) : Zparsetree.exp =
  let b_eq = zpt_eq_binder_rhs ~binder e2 in
  mk_and b_eq (mk_X (mk_G ( b_eq)))


(* ---------- GROUP identical labeled-tuple refinements into virtual tuples ---------- *)

(* Key the tuple type by its pretty-printed ZPT to group identical shapes. *)
let ltuple_signature_of_ty (ty_zls : Zelus.type_expression)
  : (string list * string list * Zparsetree.exp * string) option =
  match (to_zpt_type ty_zls).desc with
  | Zparsetree.Erefinementlabeledtuple (fields, phi) ->
      let bvars =
        List.map fst fields in
      let bases =
        List.map (fun (_n,t) ->
          match t.desc with
          | Zparsetree.Etypeconstr (Name b, []) -> b
          | _ -> failwith "State tuple: base must be Name([])"
        ) fields
      in
      let key = Pprint.string_of_type (to_zpt_type ty_zls) in
      Some (bvars, bases, phi, key)
  | _ -> None

(* Collect virtual tuple groups from a Zelus refenv:
   returns a list of (names_in_state_env, bvars, bases, phi) *)
let names_from_refenv_label (nm : string) : string list =
   let len = String.length nm in
   if len >= 2 && nm.[0] = '(' && nm.[len - 1] = ')' then
     let inner = String.sub nm 1 (len - 2) in
     inner |> String.split_on_char ',' |> List.map String.trim
   else
     [nm]
 
 (* Collect virtual tuple groups from a Zelus refenv:
    returns a list of (names_in_state_env, bvars, bases, phi) *)
 let collect_virtual_tuple_groups_in_refenv
     (re : (string * Zelus.type_expression) list)
   : (string list * string list * string list * Zparsetree.exp) list =
   (* key → (bvars, bases, phi, component_names_accumulated) *)
   let tbl : (string, (string list * string list * Zparsetree.exp * string list)) Hashtbl.t =
     Hashtbl.create 7
   in
   List.iter (fun (nm, ty) ->
     match ltuple_signature_of_ty ty with
     | None -> ()
     | Some (bvars, bases, phi, key) ->
         let comps = names_from_refenv_label nm in
         (match Hashtbl.find_opt tbl key with
          | None ->
              Hashtbl.add tbl key (bvars, bases, phi, comps)
          | Some (bvars0, bases0, phi0, names0) ->
              if bvars <> bvars0 || bases <> bases0 then
                failwith "State env: inconsistent labeled-tuple shapes for a group";
              (* accumulate, then dedup *)
              let names' =
                List.sort_uniq String.compare (List.rev_append comps names0)
              in
              Hashtbl.replace tbl key (bvars0, bases0, phi0, names'))
   ) re;
 
   (* finalize: prefer binder order if component names match binders *)
   let groups = ref [] in
   Hashtbl.iter (fun _key (bvars, bases, phi, names_unsorted) ->
     let index_of x lst =
       let rec go i = function
         | [] -> None
         | y::ys -> if String.equal x y then Some i else go (i+1) ys
       in go 0 lst
     in
     let names =
       if List.for_all (fun n -> Option.is_some (index_of n bvars)) names_unsorted then
         List.sort
           (fun a b ->
              compare (Option.get (index_of a bvars)) (Option.get (index_of b bvars)))
           names_unsorted
       else
         names_unsorted
     in
     (* sanity: we only keep groups that actually have all components *)
     if List.length names = List.length bvars then
       groups := (names, bvars, bases, phi) :: !groups
     else
       ()
   ) tbl;
   List.rev !groups
let find_tuple_assignment (names:string list) (blk:Zelus.eq list Zelus.block)
  : Zelus.exp list option =
  let tuple_pat_matches (p:Zelus.pattern) =
    match p.p_desc with
    | Zelus.Etuplepat ps ->
        List.map zelus_var_name_of_pat ps = names
    | Zelus.Etypeconstraintpat (bp, _) ->
        (match bp.p_desc with
         | Zelus.Etuplepat ps -> List.map zelus_var_name_of_pat ps = names
         | _ -> false)
    | _ -> false
  in
  let rec go = function
    | [] -> None
    | eq::tl ->
      (match eq.eq_desc with
       | EQeq (pat, rhs) when tuple_pat_matches pat ->
           (match rhs.e_desc with
            | Zelus.Etuple es -> Some es
            | _ -> None)
       | _ -> go tl)
  in go blk.b_body
(* ---------- Get per-component RHSs from the state body, even if not using tuple pattern ---------- *)

let rhs_list_for_names_in_block (names:string list) (blk : Zelus.eq list Zelus.block)
  : Zelus.exp list =
  match find_tuple_assignment names blk with
  | Some es -> es
  | None ->
      (* fallback: expect separate assignments x = rhs for each component *)
      let es =
        List.map (fun x ->
          match rhs_for_var_in_block x blk with
          | Some e -> e
          | None ->
              failwith (Printf.sprintf
                "Automaton[state]: no assignment found for '%s' (tuple component)" x))
        names
      in
      es


let e_false : Zparsetree.exp = { loc = dummy_loc; desc = Zparsetree.Econst (Ebool false) }

(* G(not guard) from a Zelus expression guard_zls *)
let g_not_of_guard (guard_zls) : Zparsetree.exp =
  match guard_zls with
  | None -> mk_true                            
  | Some g -> g



let zpt_of_cond (c:Zelus.exp) : Zparsetree.exp =
  { desc = vc_gen_expression c; loc = dummy_loc }


let cond_of_escape t =
  match t.Zelus.e_cond.desc with
  | Zelus.Econdexp(guard) -> Some(guard)
  | _ -> failwith "Not handling transitions except Econdexp"


let staying_guard_of_state
  ~(ret_var_name:string)
  ~(binder:string)
  (sha : Zelus.state_handler_ann)
: Zparsetree.exp =
let rename_guard_vars (g:Zparsetree.exp) : Zparsetree.exp =
  (* Rename both [ret_var_name] and [last_ret_var_name] to [binder].
     If the variable doesn’t occur, rename_var_in_exp is a no-op. *)
  let g1 = rename_var_in_exp ret_var_name binder g in
  let g2 = rename_var_in_exp ("last_" ^ ret_var_name) binder g1 in
  g2
in
let negs_zpt =
  sha.sha_handler.s_trans
  |> List.filter_map cond_of_escape
  |> List.map (fun g_zls ->
       let g0 = { loc = dummy_loc; desc = vc_gen_expression g_zls } in
       let g' = rename_guard_vars g0 in
       mk_paren (mk_not g'))
in
match negs_zpt with
| []      -> e_true
| g :: gs -> List.fold_left mk_and g gs
let staying_guard_of_state_plain (sha : Zelus.state_handler_ann) : Zparsetree.exp =
  let negs_zpt =
    sha.sha_handler.s_trans
    |> List.filter_map cond_of_escape
    |> List.map (fun g_zls ->mk_paren (mk_not { loc = dummy_loc; desc = vc_gen_expression g_zls }))
  in
  match negs_zpt with
  | []      -> e_true
  | g :: gs -> List.fold_left mk_and g gs

let strip_last s =
  if String.length s >= 5 && String.sub s 0 5 = "last_"
  then String.sub s 5 (String.length s - 5)
  else s

(* True if both types are the same labeled-tuple refinement once converted to ZPT *)
let same_ltuple_type (t1:Zelus.type_expression) (t2:Zelus.type_expression) : bool =
  let open Zparsetree in
  let z1 = to_zpt_type t1 in
  let z2 = to_zpt_type t2 in
  match z1.desc, z2.desc with
  | Erefinementlabeledtuple (f1, p1), Erefinementlabeledtuple (f2, p2) ->
      (* conservative, but robust: compare pretty-printed forms *)
      Pprint.string_of_type z1 = Pprint.string_of_type z2
  | _ -> false

let preload_last_vars_aut (vars : (string * Zelus.type_expression) list) : unit =
  let shiftable_vars =
    (* [mode] is included so that in the "last" version of an annotation the
       mode selector is shifted to its previous value [last_mode], matching the
       [last_mode] facts emitted for the source state of each transition. *)
    "mode"
    :: (vars
        |> List.map fst
        |> List.filter (fun x -> not (String.length x >= 5 && String.sub x 0 5 = "last_")))
  in
  List.iter
    (fun (x, ty_ann_zelus) ->
      (* skip explicit last_* entries if the user wrote any *)
      if not (String.length x >= 5 && String.sub x 0 5 = "last_") then
        let ty_ann_zpt = to_zpt_refine_canon ty_ann_zelus in
        match ty_ann_zpt.desc with
        | Zparsetree.Erefinement ((ret_binder, base_ty), _pred) ->
            let base_name =
              match base_ty.desc with
              | Zparsetree.Etypeconstr (Name b, []) -> b
              | _ -> failwith "Automaton preload_last_vars_aut: base must be Etypeconstr(Name,[])"
            in
            let (_vb, _base, ann_nf) = refine_parts_of_gamma_ty ty_ann_zpt in
            let ann_nf = zpt_pred_to_nf ~binder:ret_binder ann_nf in
            ensure_last_from_annotation
              ~source_name:x
              ~base_name
              ~binder:ret_binder
              ~ann_nf
              ~shiftable_vars:(Some shiftable_vars)
        | _ ->
            (* ignore tuple-labeled refinements for now; scalar automata path only *)
            ())
    vars

let process_automaton_ref_eq_aut
  (_is_weak       : bool)
  (aut_refenv_opt : Zelus.refenv option)
  (states         : Zelus.state_handler_ann list)
  (init_state_opt : Zelus.state_exp option)
  (_tail_refenv   : Zelus.refenv option)
: unit =
  let vars = vars_of_refenv_aut aut_refenv_opt in
  if vars = [] then ()
  else begin
    let first_state = first_state_name_aut states init_state_opt in

    (* Register the automaton's mode symbols (state names) and the mode /
       mode_last selector variables before any constraint is generated, so
       annotations and the synthesized last_* bindings may refer to them
       (e.g. [mode = M3]) without producing symbols undeclared to fixpoint. *)
    let mode_names = all_mode_names_aut states in
    List.iteri ensure_mode_symbol mode_names;
    ensure_mode_var ~varname:"mode" ~modes:mode_names;
    ensure_mode_var ~varname:"last_mode" ~modes:mode_names;

    (* Use only the first user-provided refenv as the spec environment. *)
    preload_refenv_vars_aut vars;
    preload_last_vars_aut vars;

    (* Now verify each ordinary variable x in the refenv individually. *)
    List.iter
      (fun (x, ty_ann_zelus) -> begin
          let ty_ann_zpt = to_zpt_refine_canon ty_ann_zelus in
          let (ret_binder, base_name, ann_nf) = refine_parts_of_gamma_ty ty_ann_zpt in
          let ann_nf = zpt_pred_to_nf ~binder:ret_binder ann_nf in
          let (phi_ann, psi_ann) = base_ind_of_nf ann_nf in

          (* HEAD CHECK:
              The annotation head phi_ann constrains the FIRST value of x, not
              its 'init'. 'init x = e_init' only sets (last x) for the very
              first instant; it is generally NOT the first value x takes.
              The first value of x is the RHS of x's equation in the initial
              state, evaluated with every 'last y' replaced by its 'init y'
              (since at t=0 we have last y = init y). Check THAT against
              phi_ann.

              This must be RELATIONAL: x's rhs may reference the *current*
              value of another automaton variable (e.g. `x = last x + vel`),
              and that co-referenced current var must be pinned to its own
              first value rather than left free. So we take the conjunction of
              the first-value equations of ALL vars assigned in the initial
              state (x's own equation uses [ret_binder] as its lhs) — the same
              relational form the tail check uses — and substitute last_y by
              init y throughout. *)
          let init_of_last nm : Zparsetree.exp option =
            if String.length nm >= 5 && String.sub nm 0 5 = "last_" then
              let y = String.sub nm 5 (String.length nm - 5) in
              match Hashtbl.find_opt init_table y with
              | Some e_init_y ->
                  Some { desc = vc_gen_expression e_init_y; loc = dummy_loc }
              | None -> None
            else None
          in
          let rec subst_last (e : Zparsetree.exp) : Zparsetree.exp =
            match e.desc with
            | Zparsetree.Evar (Name s) ->
                (match init_of_last s with Some e' -> e' | None -> e)
            | Zparsetree.Eapp (ai, fn, args) ->
                { e with desc =
                    Zparsetree.Eapp (ai, subst_last fn, List.map subst_last args) }
            | Zparsetree.Etuple es ->
                { e with desc = Zparsetree.Etuple (List.map subst_last es) }
            | _ -> e
          in
          (* Head and globally-base are t=0 checks: run them with stream/last
             facts neutralized (see [neutralize_stream_facts_for_t0]), restoring
             the full env before the inductive/tail check below. *)
          let saved_t0_gamma = neutralize_stream_facts_for_t0 (List.map fst vars) in
          let ok_head =
            match phi_ann.desc with
            | Zparsetree.Econst (Ebool true) -> true
            | _ ->
                let first_sha = find_state_by_name_aut states first_state in
                (* conj && nxt(globally conj), where conj is the relational
                   first-instant predicate over all assigned vars. *)
                let rel_nf =
                  relational_nf_of_block
                    ~x ~binder:ret_binder first_sha.sha_handler.s_body
                in
                let (conj_head, _) = base_ind_of_nf rel_nf in
                (* At the first instant the automaton is in its initial state,
                   so [mode = first_state] is a sound hypothesis. Pinning it
                   lets initial refinements that mention [mode] be discharged
                   (otherwise [mode] is free and the check must hold for every
                   mode, which is generally impossible at t=0). *)
                (* mode-variable pin DISABLED: the examples are now mode-free,
                   so initial refinements no longer mention [mode]. The current
                   [oei]/[thr]/[lg]/etc. are already pinned at t=0 by the
                   relational block (conj_head), so this is unnecessary.
                     let mode_now_fact =
                       exclusive_mode_fact "mode" first_state mode_names in
                     let lhs_pred = mk_and mode_now_fact (subst_last conj_head) in *)
                let lhs_pred = subst_last conj_head in
                run_subtyping_pred
                  ~cid:5
                  ~name:(x ^ ":aut-head")
                  ~binder:ret_binder
                  ~base:base_name
                  lhs_pred phi_ann
          in
          if not ok_head then begin
            gamma := saved_t0_gamma;
            failwith
              (Printf.sprintf
                  "Liquid type error: automaton variable %s violates its initial refinement" x)
          end;

          (* GLOBALLY-BASE CHECK:
              [nxt(globally(P))] requires P to hold at the FIRST instant, not
              only to be *preserved* by transitions (which is all the tail
              check below verifies). Without this base case, a
              preserved-but-false invariant type-checks vacuously: a conserved
              quantity [Q < c] passes for ANY bound c, and even a blatantly
              false [x > 1000000] passes because it is inductively preserved.

              The first instant's values are given by the initial state's
              relational first-value predicate with every [last y] replaced by
              [init y] (same construction as the head check). [psi_ann] (the
              body under [globally]) may itself reference [last y] — e.g. a
              guard on [last_vel] — so substitute those to their [init] values
              as well, since at the first instant [last y = init y]. *)
          let ok_base_ind =
            match psi_ann.desc with
            | Zparsetree.Econst (Ebool true) -> true
            | _ ->
                let first_sha = find_state_by_name_aut states first_state in
                let rel_nf =
                  relational_nf_of_block
                    ~x ~binder:ret_binder first_sha.sha_handler.s_body
                in
                let (conj_head, _) = base_ind_of_nf rel_nf in
                (* [mode = first_state] holds at the first instant (see head
                   check above); pin it so a globally body mentioning [mode]
                   is evaluated in the correct initial state. *)
                (* mode-variable pin DISABLED: the examples are now mode-free,
                   so initial refinements no longer mention [mode]. The current
                   [oei]/[thr]/[lg]/etc. are already pinned at t=0 by the
                   relational block (conj_head), so this is unnecessary.
                     let mode_now_fact =
                       exclusive_mode_fact "mode" first_state mode_names in
                     let lhs_pred = mk_and mode_now_fact (subst_last conj_head) in *)
                let lhs_pred = subst_last conj_head in
                run_subtyping_pred
                  ~cid:5
                  ~name:(x ^ ":aut-globally-base")
                  ~binder:ret_binder
                  ~base:base_name
                  lhs_pred (subst_last psi_ann)
          in
          (* Restore the full environment (stream invariants + last facts) for
             the inductive/tail check, which relies on them. *)
          gamma := saved_t0_gamma;
          if not ok_base_ind then
            failwith
              (Printf.sprintf
                  "Liquid type error: automaton variable %s violates its initial (globally-base) refinement" x);

          (* (* INDUCTION HYPOTHESIS:
              last_x gets the tail part of the REQUIRED annotation. *)
          ensure_last_from_annotation
            ~source_name:x
            ~base_name
            ~binder:ret_binder
            ~ann_nf; *)
          (* TAIL CHECK:
              synthesize the automaton NF, discard its head, and compare only the tail. *)
          let lhs_nf =
            automaton_var_nf_aut
              ~x
              ~binder:ret_binder
              ~base_name
              ~first_state
              ~refvars:(List.map fst vars)
              states
          in
          let ann_nf_lhs = zpt_pred_to_nf ~binder:ret_binder lhs_nf in
          let (_phi_aut, psi_aut) = base_ind_of_nf ann_nf_lhs in

          let ok_tail =
            run_subtyping_pred
              ~cid:5
              ~name:(x ^ ":aut-tail")
              ~binder:ret_binder
              ~base:base_name
              psi_aut
              psi_ann
          in

          if not ok_tail then
            failwith
              (Printf.sprintf
                  "Liquid type error: automaton variable %s violates its inductive refinement" x);

          (* Success. Re-bind x by its INVARIANT only (not the full annotation):
             a later refenv variable's inductive check must see x's preserved
             invariant, never x's first-value head as a standing fact (see
             [invariant_only_type]). *)
          add_binding x (invariant_only_type ty_ann_zpt)
        end)
      vars;
    (* All intra-automaton inductive checks are done. Restore each variable's
       FULL declared (temporal) type for downstream use — e.g. the node's
       return-alias check compares against the full [globally(...)] annotation,
       not the invariant-only form used as an inductive hypothesis above. *)
    List.iter
      (fun (x, ty_ann_zelus) -> add_binding x (to_zpt_refine_canon ty_ann_zelus))
      vars
  end
        

(* Base sort of an inferred Zelus type.  The liquid pass runs after [Typing]
   (see compiler/main/compiler.ml), so [e_typ] on every expression is resolved. *)
let rec base_of_deftype (t : Deftypes.typ) : string option =
  match t.t_desc with
  | Deftypes.Tlink t'          -> base_of_deftype t'
  | Deftypes.Tconstr (q, _, _) ->
      if      q = Initial.int_ident   then Some "int"
      else if q = Initial.float_ident then Some "float"
      else if q = Initial.bool_ident  then Some "bool"
      else None
  | _ -> None

(* An equation with NO refinement annotation: [let n = theta in ...].

   Previously dropped on the floor, which left [n] absent from gamma — so any
   later query about [n] saw an undeclared symbol and the refinement of whatever
   [n] was defined from was lost. Install what we can instead:

   - stateless RHS (constant, alias, arithmetic over in-scope vars): the singleton
     [v = rhs && X(G(v = rhs))], via [synth_nf_of_rhs];
   - stateful RHS ([fby], [last], reset blocks) or a self-recursive definition:
     only [{v:base | true}]. The singleton would be unsound there — the value
     changes between instants, so [v = rhs] does not hold at every instant — but
     declaring the variable still beats leaving it dangling.

   With no determinable base sort we bind nothing, as before: a wrong sort would
   make fixpoint reject the query outright. *)

(* Would a synthesized singleton for this RHS name a symbol the query never
   declares?  [Gen.to_fq] emits function sorts for the four LTL operators only,
   plus one SCALAR bind per gamma entry — and a verified function's own name is
   bound as a scalar (its return value), not as a function. So an application of
   anything but an interpreted operator has no sort to be applied at. *)
let rec synthesizable_rhs (e : Zelus.exp) : bool =
  match e.e_desc with
  | Zelus.Eapp (_, fexp, args) ->
      (match applied_user_fun_name fexp with
       | Some _ -> false                   (* named callee: no function sort *)
       | None   -> List.for_all synthesizable_rhs args)   (* operator: fine *)
  | Zelus.Etuple es
  | Zelus.Eop (_, es) -> List.for_all synthesizable_rhs es
  | _ -> true

(* The callee's return refinement, instantiated with the actuals, for an
   unannotated [let y = f a]. Same rule the annotated path uses; without it the
   singleton would be [v = f a], which has no sort. *)
let call_ret_nf_of_rhs (rhs : Zelus.exp) : (Zparsetree.exp * string) option =
  match rhs.e_desc with
  | Zelus.Eapp (_, fexp, args) ->
      (match applied_user_fun_name fexp with
       | Some fname ->
           (match Hashtbl.find_opt fun_sigs fname with
            | Some fsig ->
                (try Some (instantiate_fun_ret_nf fsig args, fsig.ret_base)
                 with _ -> None)
            | None -> None)
       | None -> None)
  | _ -> None

let process_unannotated_scalar_eq (x : string) (rhs : Zelus.exp) : unit =
  let base_opt =
    match base_of_deftype rhs.e_typ with
    | Some b -> Some b
    | None ->
        (* Fall back to the RHS shape: a literal carries its own sort, and an
           alias can borrow the sort recorded for the variable it copies. *)
        (match rhs.e_desc with
         | Zelus.Econst i -> (try Some (snd (literal_and_base i)) with _ -> None)
         | _ ->
             (match rhs_var_name rhs with
              | Some y ->
                  (match find_binding y with
                   | Some ty -> let (_, b, _) = refine_parts_of_gamma_ty ty in Some b
                   | None -> None)
              | None -> None))
  in
  (* A call to a function with a recorded signature carries its own return
     refinement and its own base, so it needs neither of the above. *)
  match call_ret_nf_of_rhs rhs with
  | Some (call_nf, ret_base) ->
      (* debug (Printf.sprintf "[NF:let-noann call] %s"
               (pp_nf_as_type ~binder:value_var ~base:ret_base call_nf)); *)
      add_binding x (mk_refine value_var (String.lowercase_ascii ret_base) call_nf)
  | None ->
  match base_opt with
  | None -> ()
      (* debug (Printf.sprintf
               "[NF:let-noann] %s: base sort undetermined, no binding installed" x) *)
  | Some base_name ->
      let opaque =
        match rhs.e_desc with
        | Zelus.Eop (Zelus.Efby, _)
        | Zelus.Eop (Zelus.Eunarypre, _)
        | Zelus.Eblock _ -> true            (* stateful: v = rhs is not an invariant *)
        | _ ->
            (* [last y] ANYWHERE in the RHS, not just at the head: the singleton
               would name a [last_y] ghost that only the annotated paths install,
               leaving an undeclared symbol in every later query. *)
            expr_mentions x rhs
            || collect_last_vars rhs <> []
            || not (synthesizable_rhs rhs)
      in
      let nf_opt =
        if opaque then None
        else synth_nf_of_rhs ~binder:value_var base_name rhs
      in
      let pred = match nf_opt with Some nf -> nf | None -> mk_and mk_true (mk_X mk_true) in
      (* debug (Printf.sprintf "[NF:let-noann] %s"
               (pp_nf_as_type ~binder:value_var ~base:base_name pred)); *)
      add_binding x (mk_refine value_var (String.lowercase_ascii base_name) pred)

let rec flatten_equation_group eqs =
  List.concat_map (fun (eq : Zelus.eq) -> match eq.eq_desc with
    | EQand es | EQbefore es -> flatten_equation_group es
    | _ -> [eq]) eqs

(* Tuple derivatives retain one product memory until Aform. The parser exposes
   its components with a separate equation [(x, y) = memory]. Collect these
   aliases before checking the unordered recursive group. Never infer an alias
   from a scalar equation: arbitrary local computations are not constants. *)
let derivative_tuple_aliases eqs =
  List.filter_map (fun (eq : Zelus.eq) ->
    match eq.eq_desc with
    | EQeq ({p_desc = Etuplepat ps; _}, {e_desc = Elocal id; _}) ->
        let rec components = function
          | [] -> Some []
          | {p_desc = Evarpat x; _} :: ps ->
              Option.map (fun xs -> x :: xs) (components ps)
          | _ -> None in
        Option.map (fun xs -> id.Zident.num, xs) (components ps)
    | _ -> None) (flatten_equation_group eqs)

(* T-DER-FIN (NFM manuscript, Fig. 5, pp. 14--15).
   The derivative annotation supplies safety phi; the refinement on each
   initializer/reset expression supplies its user-chosen differential invariant.
   Segment entry, pre-reset state and arbitrary flow state are DISTINCT symbols.
   In particular, neither safety nor the candidate invariant at the arbitrary
   flow state may be assumed while proving the differential obligation. *)
let process_derivative ~aliases (eq : Zelus.eq) : unit =
  match eq.eq_desc, eq.eq_der_type with
  | EQder (id, rhs, init, handlers), Some safety_type ->
      let name = match List.assoc_opt id.Zident.num aliases with
        | Some xs -> "(" ^ String.concat "," (List.map zident_pretty xs) ^ ")"
        | None -> zident_pretty id in
      let fail message =
        Format.eprintf "%aT-DER-FIN (%s): %s@."
          Zlocation.output_location eq.eq_loc name message;
        failwith ("T-DER-FIN: " ^ message) in
      let fields (annotation : Zelus.type_expression) =
        let fields, pred = match annotation.desc with
          | Zelus.Erefinement ((binder, base), pred) -> [binder, base], pred
          | Zelus.Erefinementlabeledtuple (fields, pred) -> fields, pred
          | _ -> fail "a user-supplied scalar or labeled-tuple refinement is required" in
        if fields = [] then fail "the continuous state must not be empty";
        let names = List.map fst fields in
        if List.length (List.sort_uniq String.compare names) <> List.length names then
          fail "refinement component binders must be distinct";
        List.iter (fun (_, base) -> match base.Zelus.desc with
          | Zelus.Etypeconstr (Name ("float" | "real"), []) -> ()
          | _ -> fail "each continuous state component must be a scalar float") fields;
        names, pred in
      let binders, _ = fields safety_type in
      let arity = List.length binders in
      let scalar = match safety_type.desc with
        | Zelus.Erefinement _ -> true | _ -> false in
      let components =
        if scalar then [id]
        else match List.assoc_opt id.Zident.num aliases with
          | Some xs when List.length xs = arity -> xs
          | _ -> fail "a tuple derivative must be destructured into its scalar components" in
      let states = List.mapi (fun i _ ->
        if scalar then "#hybrid_state" else "#hybrid_state_" ^ string_of_int i) binders in
      let component_states = List.map2 (fun x s -> x.Zident.num, s) components states in
      let constants = ref Zmisc.S.empty in
      let zero = { desc = Econst (Efloat 0.0); loc = dummy_loc } in
      let binary op a b = mk_app (mk_var op) [a; b] in
      let implies = binary "=>" in
      let global n =
        match find_binding n with
        | Some ty ->
            let _, base, _ = refine_parts_of_gamma_ty ty in
            if not (List.mem (String.lowercase_ascii base) ["float"; "real"; "int"])
            then fail ("expected a numeric constant: " ^ n);
            constants := Zmisc.S.add n !constants;
            mk_var n
        | None -> fail ("no verified constant binding for " ^ n) in
      (* Discrete reset streams (T-FBY + T-LETREC, NFM extension App. D.1).
         Each [let rec s = e0 fby e1 in body] occurring in an initializer or
         reset value, optionally annotated [s : {v | tau}], becomes a fresh
         symbol known only to satisfy the globally part of tau (if any).
         Every value of s satisfies G(p) by induction on fby:
         p(e0) and p(s) => p(e1). e0, e1 and tau may read only
         verified constants and s itself, never the continuous state, so the
         induction is closed whatever instants the stream is sampled at. *)
      let streams = ref [] in
      let subst n by p =
        let rec replace (p : Zparsetree.exp) =
          match p.desc with
          | Evar (Name m) when m = n -> by
          | Eapp (ai, f, args) -> {p with desc = Eapp (ai, f, List.map replace args)}
          | Etypeconstraint (q, t) -> {p with desc = Etypeconstraint (replace q, t)}
          | _ -> p in
        replace p in
      let strip_globally p = match p.desc with
        | Eapp (_, {desc = Evar (Name "globally")}, [p]) -> p
        | _ -> p in
      let rec convert ?(binders=[]) ?(locals=[]) ?(last=false) ?(self=true) (e : Zelus.exp) =
        let recur = convert ~binders ~locals ~last ~self in
        match e.e_desc with
        | Zelus.Elet ({l_rec = true; l_eq = [{eq_desc = EQeq (pat,
              {e_desc = Zelus.Eop (Zelus.Efby, [first; next]); _}); _}]; _}, body) ->
            let s, annotation = match pat.p_desc with
              | Zelus.Etypeconstraintpat ({p_desc = Evarpat s; _}, annotation) ->
                  s, Some annotation
              | Zelus.Evarpat s -> s, None
              | _ -> fail "a recursive reset stream must bind a single scalar" in
            let r = gensym "hybrid_stream" in
            (* A refinement is checked with its stream meaning, not demanded
               in a particular form: an unwrapped conjunct constrains only the
               first instant (cf. tests/pos/fby01.zls) and is checked against
               e0 alone; a globally(p) conjunct is proven by fby induction.
               Only the globally part holds at every sampled value, so only it
               is assumed at segment entry. Whatever is not assumed must be
               unnecessary for the T1/T2 obligations, or those fail. *)
            let rec conjuncts (p : Zparsetree.exp) = match p.desc with
              | Eapp (_, {desc = Evar (Name "&&"); _}, [a; b]) -> conjuncts a @ conjuncts b
              | _ -> [p] in
            let always, initially = match annotation with
              | None -> [], []
              | Some annotation -> (match fields annotation with
                  | [binder], pred ->
                      List.partition_map (fun (c : Zparsetree.exp) -> match c.desc with
                        | Eapp (_, {desc = Evar (Name "globally")}, [p]) -> Left p
                        | _ -> Right c)
                        (conjuncts (convert ~binders:[binder, r] ~self:false pred))
                  | _ -> fail "a recursive reset stream must be a scalar refinement") in
            let stream_locals = [s.Zident.num, r] in
            let first = convert ~locals:stream_locals ~self:false first in
            let next = convert ~locals:stream_locals ~self:false next in
            (* Recorded even when unannotated: the symbol must be bound in
               the solver environment; its obligations are then trivial. *)
            let tau = mk_big_and always in
            streams := (r, tau, subst r first (mk_big_and (always @ initially)),
                        if always = [] then mk_true else subst r next tau) :: !streams;
            convert ~binders ~locals:((s.Zident.num, r) :: locals) ~last ~self body
        | Zelus.Econst (Efloat _ | Eint _ | Ebool _ as c) ->
            { desc = Econst (fst (literal_and_base c)); loc = e.e_loc }
        | Zelus.Elocal x when List.mem_assoc x.Zident.source binders ->
            mk_var (List.assoc x.Zident.source binders)
        | Zelus.Elocal x when List.mem_assoc x.Zident.num locals ->
            mk_var (List.assoc x.Zident.num locals)
        | Zelus.Elocal x when List.mem_assoc x.Zident.num component_states ->
            if not self then fail "initializer cannot read the current state";
            mk_var (List.assoc x.Zident.num component_states)
        | Zelus.Elast x when last && List.mem_assoc x.Zident.num component_states ->
            mk_var (List.assoc x.Zident.num component_states)
        | Zelus.Eglobal { lname = Name n } when List.mem_assoc n binders ->
            mk_var (List.assoc n binders)
        | Zelus.Eglobal { lname = Name n } -> global n
        | Zelus.Eglobal { lname = Modname {qual; id = n} }
            when qual = Modules.current.name -> global n
        | Zelus.Etypeconstraint (inner, _) -> recur inner
        | Zelus.Eapp (ai, f, args) when not ai.app_statefull ->
            let op = match f.e_desc with
              | Zelus.Eglobal { lname = Name op } -> op
              | Zelus.Eglobal { lname = Modname {qual; id = op} }
                  when qual = Initial.stdlib_module -> op
              | _ -> fail "only standard polynomial operators are supported" in
            let args = List.map recur args in
            (match op, args with
             | ("~-" | "~-."), [a] -> binary "-." zero a
             | ("~+" | "~+."), [a] -> a
             | ("+" | "+." | "-" | "-." | "*" | "*."
               | "<" | "<=" | ">" | ">=" | "=" | "&&" | "||"), [_; _]
             | "not", [_] | "globally", [_] -> mk_app (mk_var op) args
             | _ -> fail ("unsupported hybrid expression: " ^ op))
        | _ -> fail "this rule supports polynomial expressions in the derivative state and verified global constants" in
      let predicate annotation =
        let binders, pred = fields annotation in
        if List.length binders <> arity then fail "segment refinement arity mismatch";
        let pred = convert ~binders:(List.combine binders states) pred in
        (* A derivative annotation denotes a continuous invariant. Accept
           either a plain predicate or one outer globally wrapper only. *)
        strip_globally pred in
      let values ?(last=false) ~initial expression =
        let rec unpack locals expression =
          match expression.Zelus.e_desc with
          | Zelus.Elet ({l_rec = false; l_eq = [
              {eq_desc = EQeq ({p_desc = Etuplepat ps; _},
                {e_desc = Elast old; _}); _}]; _}, body)
              when not scalar && last && not initial && Zident.compare old id = 0 ->
              if List.length ps <> arity then fail "pre-reset snapshot arity mismatch";
              let locals = List.map2 (fun p state -> match p.Zelus.p_desc with
                | Evarpat x -> x.Zident.num, state
                | _ -> fail "expected scalar components in the pre-reset snapshot") ps states in
              unpack locals body
          | _ ->
              let es = if scalar then [expression] else match expression.Zelus.e_desc with
                | Zelus.Etuple es when List.length es = arity -> es
                | _ -> fail "expected a tuple expression with one value per state component" in
              List.map (convert ~locals ~self:(not initial) ~last) es in
        unpack [] expression in
      let safety = predicate safety_type in
      let rhs = values ~initial:false rhs in
      let guards = List.map (fun (h : Zelus.exp Zelus.present_handler) ->
        match h.p_cond.desc with
        | Zelus.Econdexp {e_desc = Zelus.Eop (Zelus.Eup, [u])} ->
            convert ~last:true u
        | _ -> fail "each reset must have a single up(polynomial) guard") handlers in
      let init = match init with
        | Some e -> e
        | None ->
            (match Hashtbl.find_opt hybrid_init_table id.Zident.num with
             | Some e -> e
             | None -> fail "an explicitly annotated initializer is required") in
      let segment label precondition ~initial expression =
        match expression.Zelus.e_desc with
        | Zelus.Etypeconstraint (value, annotation) ->
            let invariant = predicate annotation in
            let value = values ~last:(not initial) ~initial value in
            label, precondition, value, invariant
        | _ -> fail (label ^ " requires an expression refinement specifying its inductive invariant") in
      let segments =
        segment "T1" mk_true ~initial:true init ::
        List.mapi (fun i (h : Zelus.exp Zelus.present_handler) ->
          segment (Printf.sprintf "T2-%d" (i + 1))
            (mk_and safety (mk_eq (List.nth guards i) zero))
            ~initial:false h.p_body) handlers in
      (* Stream symbols occur only in entry values (evaluated at pre), never
         in a flow formula; the zero entry serves arithmetic validation. *)
      let derivatives = List.map2 (fun state rhs -> Name state, rhs) states rhs @
        List.map (fun n -> Name n, zero) (Zmisc.S.elements !constants) @
        List.map (fun (r, _, _, _) -> Name r, zero) !streams in
      let derivative p =
        try differentiate_predicate ~derivatives p with
        | Predicate_derivative_error (_, message) -> fail message in
      (* Validate arithmetic without assigning a separate semantics to terms. *)
      let term_derivative term =
        match (derivative (mk_eq term zero)).desc with
        | Eapp (_, _, [dt; _]) -> dt
        | _ -> assert false in
      ignore (derivative safety);
      List.iter (fun r -> ignore (term_derivative r)) rhs;
      List.iter (fun (_, pre, value, invariant) ->
        ignore (derivative pre); List.iter (fun v -> ignore (term_derivative v)) value;
        ignore (derivative invariant)) segments;
      let guard_derivatives = List.map term_derivative guards in
      (* At a genuine upward crossing of a C^1 guard, du >= 0: a guard that is
         decreasing at the crossing is positive just before it. This is the
         meaning of up(u) and needs only C^1 regularity, which polynomial
         guards and vector fields provide. We deliberately assume nothing of
         higher order (e.g. that du = 0 forces ddu = 0): facts such as "the
         ball is not at rest on the floor" must instead be proven by an
         inductive invariant (see bouncing_ball.zls). This fact concerns only
         the pre-reset state, never an arbitrary state of the next flow. *)
      let crossing_conditions = List.map (fun du ->
        binary ">=" du zero) guard_derivatives in
      let fresh prefix =
        let rec next () =
          let n = gensym prefix in
          if Zmisc.S.mem n !constants || n = name then next () else n in
        next () in
      let pre_names = List.map (fun _ -> fresh "hybrid_pre") states in
      let start_names = List.map (fun _ -> fresh "hybrid_start") states in
      let flow_names = List.map (fun _ -> fresh "hybrid_flow") states in
      let pre = List.map mk_var pre_names and start = List.map mk_var start_names
      and flow = List.map mk_var flow_names in
      (* Simultaneous substitution prevents a component's replacement from
         being interpreted as another component of the vector field. *)
      let at values p =
        let renaming = List.combine states values in
        let rec replace (p : Zparsetree.exp) =
          match p.desc with
          | Evar (Name n) -> (match List.assoc_opt n renaming with
              | Some v -> v | None -> p)
          | Eapp (ai, f, args) -> {p with desc = Eapp (ai, f, List.map replace args)}
          | _ -> p in
        replace p in
      (* Conditional domain facts retain uncertainty about activity at entry.
         Never infer activation from safety or from u <= 0 alone. The prose
         on p. 14 requires u=0 AND du<0 (the displayed implication is a typo). *)
      let domain = mk_big_and (List.map2 (fun u du ->
        let active = mk_or (binary "<" (at start u) zero)
          (mk_and (mk_eq (at start u) zero) (binary "<" (at start du) zero)) in
        implies active (binary "<=" (at flow u) zero)) guards guard_derivatives) in
      (* Build an isolated solver environment. In particular, existing local
         aliases or last_* ghosts must not pin the arbitrary flow state. *)
      let stream_names = List.map (fun (r, _, _, _) -> r) !streams in
      let env = List.map (fun n -> mk_refine n "float" mk_true)
          (pre_names @ start_names @ flow_names @ stream_names) @
        List.map (fun n -> match find_binding n with
          | Some ty -> invariant_only_type ty
          | None -> assert false) (Zmisc.S.elements !constants) in
      let prove ?(quiet=false) label lhs goal =
        match goal.desc with
        | Econst (Ebool true) -> true
        | _ ->
            let label = name ^ ":" ^ label in
            (* Fixpoint rejects a RHS that simplifies to an empty conjunction
               (e.g. D(x=0) for x'=0). Name the goal in the environment so
               these valid constant obligations still have an atomic RHS. *)
            let goal_name = fresh "hybrid_goal" in
            let env = mk_refine goal_name "bool" (mk_eq (mk_v ()) goal) :: env in
            let query = Gen.to_fq value_var ~cid:5
              ~lhs:(mk_refine value_var "float" lhs)
              ~rhs:(mk_refine value_var "float" (mk_eq (mk_var goal_name) mk_true))
              ~env () in
            fixpoint_is_safe ~label ~quiet query in
      (* fby induction for each reset stream; afterwards each stream symbol
         may be assumed to satisfy its refinement at segment entry. *)
      List.iteri (fun i (_, tau, base, step) ->
        let label = Printf.sprintf "stream-%d" (i + 1) in
        if not (prove (label ^ "-base") mk_true base) then
          fail (name ^ ":" ^ label ^ "-base obligation failed (initial fby value)");
        if not (prove (label ^ "-step") tau step) then
          fail (name ^ ":" ^ label ^ "-step obligation failed (fby successor)"))
        (List.rev !streams);
      let stream_facts = List.map (fun (_, tau, _, _) -> tau) !streams in
      List.iteri (fun segment_index (label, source, value, invariant) ->
        let source = if segment_index = 0 then source else
          mk_and source (List.nth crossing_conditions (segment_index - 1)) in
        let assignments = List.map2 (fun s value -> mk_eq s (at pre value)) start value in
        let assumptions = mk_big_and (at pre source :: assignments @ stream_facts) in
        let is_safe ?(quiet=false) suffix lhs goal =
          prove ~quiet (label ^ "-" ^ suffix) lhs goal in
        let check suffix lhs goal =
          if not (is_safe suffix lhs goal) then
            fail (name ^ ":" ^ label ^ "-" ^ suffix ^ " obligation failed") in
        check "establish" assumptions
          (mk_and (at start safety) (at start invariant));
        (* Differential cuts, in annotation order. Every conjunct is
           established at entry above, and may constrain the flow state only
           AFTER its own preservation check succeeds. Neither the conjunct
           currently being checked nor any later conjunct is assumed. *)
        let rec conjuncts p = match p.desc with
          | Eapp (_, {desc = Evar (Name "&&"); _}, [p; q]) ->
              conjuncts p @ conjuncts q
          | _ -> [p] in
        let parts = conjuncts invariant in
        let proven = ref [] in
        (* Each atomic comparison may use its own fixed polynomial cofactor.
           As in differential induction, both sides of AND and OR must have
           preservation proofs. Negation is pushed to the comparison first.
           No candidate predicate is added to the flow assumptions here. *)
        let rec check_darboux suffix lhs negated p =
          let recur = check_darboux suffix lhs in
          match p.desc with
          | Etypeconstraint (p, _) -> recur negated p
          | Eapp (_, {desc = Evar (Name ""); _}, [p]) -> recur negated p
          | Eapp (_, {desc = Evar (Name "not"); _}, [p]) -> recur (not negated) p
          | Eapp (_, {desc = Evar (Name ("&&" | "||")); _}, [p; q]) ->
              recur negated p; recur negated q
          | Eapp (_, {desc = Evar (Name ("=" | "<" | "<=" | ">" | ">=")); _}, [a; b]) ->
              (* Factor matching ignores the sign of h, so a-b also finds
                 witnesses for upper bounds and negated comparisons. *)
              let h = binary "-." a b in
              let atom = if negated then mk_not p else p in
              let candidates = List.sort_uniq (fun a b -> String.compare
                (Pprint.string_of_expr a) (Pprint.string_of_expr b))
                (darboux_cofactors ~polynomial:h invariant @
                 darboux_cofactors ~polynomial:(binary "-." b a) invariant) in
              let accepted = List.exists (fun cofactor ->
                let goal = differentiate_predicate ~cofactor ~derivatives atom in
                let safe = is_safe ~quiet:true (suffix ^ "-darboux") lhs (at flow goal) in
                if safe then debug (Printf.sprintf "[Darboux] %s:%s-%s: %s"
                  name label suffix (Pprint.string_of_expr goal));
                safe) candidates in
              if accepted then incr Stats.darboux_atoms
              else begin
                let goal = at flow (derivative atom) in
                check suffix lhs goal;
                if not (Stats.trivial goal) then incr Stats.di_atoms end
          | _ ->
              let atom = if negated then mk_not p else p in
              let goal = at flow (derivative atom) in
              check suffix lhs goal;
              if not (Stats.trivial goal) then incr Stats.di_atoms in
        List.iteri (fun i part ->
          let suffix = if List.length parts = 1 then "flow" else
            Printf.sprintf "flow-%d" (i + 1) in
          let lhs = mk_big_and
            [assumptions; at start invariant; domain; mk_big_and !proven] in
          if !proven <> [] then incr Stats.cut_checks;
          check_darboux suffix lhs false part;
          proven := at flow part :: !proven) parts;
        if guards <> [] then incr Stats.guarded_segments;
        check "bridge" (mk_big_and [assumptions; domain; at flow invariant])
          (at flow safety)) segments;
      (* T3: only the verified safety invariant is exported to the body. *)
      let names = List.map zident_pretty components in
      List.iteri (fun i component ->
        let values = List.mapi (fun j n -> if i = j then mk_v () else mk_var n) names in
        add_binding component (mk_refine value_var "float" (mk_G (at values safety)))) names
  | _ -> invalid_arg "process_derivative: expected an annotated derivative"

let rec process_let_eq ?(aliases=[]) (eq : Zelus.eq) : unit =
      match eq.eq_desc with
      | EQder _ when eq.eq_der_type <> None ->
          process_derivative ~aliases eq
      | EQand eqs | EQbefore eqs -> List.iter (process_let_eq ~aliases) eqs
      | EQeq (pat, rhs) -> begin
          match pat.p_desc with
          | Etypeconstraintpat (bp, ty_ann_zelus) -> begin
              match bp.p_desc with
              | Zelus.Etuplepat _ps -> begin
                  (* Tuple pattern: detect (tuple) fby (tuple) AND recursion *)
                  match rhs.e_desc with
                  | Zelus.Eop (Zelus.Efby, [e1; e2]) -> (
                      let is_tuple e =
                        match e.e_desc with Zelus.Etuple _ -> true | _ -> false
                      in
                      let mentions =
                        (* crude check: “let rec” in syntax is upstream; here we check semantic recursion *)
                        expr_mentions_any
                          (List.map zelus_var_name_of_pat _ps)
                          rhs
                      in
                      if is_tuple e1 && is_tuple e2 && mentions then
                        process_let_rec_tuple_fby pat rhs
                      else
                        process_tuple_let_eq pat rhs
                    )
                  | _ ->
                      process_tuple_let_eq pat rhs
                end
              | Zelus.Evarpat _ ->
                  (* existing scalar let path *)
                  process_scalar_eq bp ty_ann_zelus rhs
              | _ ->
                  failwith "Unsupported let pattern"
            end
          (* Unannotated scalar equation: infer what we can (see
             [process_unannotated_scalar_eq]).  Unannotated tuple patterns still
             carry no refinement. *)
          | Zelus.Evarpat id -> process_unannotated_scalar_eq (zident_pretty id) rhs
          | _ -> ()
        end
      (* Also recorded up front by [preload_block_lasts]; [replace] keeps the two
         in agreement instead of stacking shadowed entries. *)
      | EQinit(id,e) -> debug((zident_pretty id)); Hashtbl.replace init_table ((zident_pretty id)) e
      | EQautomatonRef (is_weak, aut_refenv_opt, states, init_state_opt, tail_refenv_opt) ->
        process_automaton_ref_eq_aut
          is_weak
          aut_refenv_opt
          states
          init_state_opt
          tail_refenv_opt
      | EQautomaton(_,_,_) -> ()
      | _ -> ()
    ;;

let process_equation_group eqs =
  let eqs = flatten_equation_group eqs in
  let aliases = derivative_tuple_aliases eqs in
  (* Verified continuous facts must be available to the tuple destructuring
     and to downstream algebraic equations, irrespective of source order. *)
  let derivatives, rest = List.partition (fun (eq : Zelus.eq) ->
    match eq.eq_desc with EQder _ -> eq.eq_der_type <> None | _ -> false) eqs in
  List.iter (process_let_eq ~aliases) (derivatives @ rest)

(* Inventory derivatives even under syntax this first implementation cannot
   verify. This prevents unsupported placements (and the main fast path) from
   silently accepting an annotated equation without discharging its premises. *)
let rec hybrid_equations_exp (e : Zelus.exp) =
  let expressions es = List.concat_map hybrid_equations_exp es in
  match e.e_desc with
  | Zelus.Elet (l, body) -> hybrid_equations_list l.l_eq @ hybrid_equations_exp body
  | Zelus.Eblock (b, body) -> hybrid_equations_block b @ hybrid_equations_exp body
  | Zelus.Eapp (_, f, es) -> expressions (f :: es)
  | Zelus.Eop (_, es) | Zelus.Etuple es | Zelus.Econstr1 (_, es) -> expressions es
  | Zelus.Eseq (a, b) -> expressions [a; b]
  | Zelus.Etypeconstraint (e, _) | Zelus.Eassume e | Zelus.Erecord_access (e, _) ->
      hybrid_equations_exp e
  | Zelus.Erecord fields -> expressions (List.map snd fields)
  | Zelus.Erecord_with (e, fields) -> expressions (e :: List.map snd fields)
  | Zelus.Ematch (_, e, hs) -> expressions (e :: List.map (fun h -> h.Zelus.m_body) hs)
  | Zelus.Epresent (hs, other) ->
      List.concat_map (fun h -> hybrid_equations_condition h.Zelus.p_cond) hs @
      expressions (List.map (fun h -> h.Zelus.p_body) hs @ Option.to_list other)
  | Zelus.Eperiod p -> expressions (p.p_period :: Option.to_list p.p_phase)
  | _ -> []
and hybrid_equations_list eqs =
  List.concat_map (fun (eq : Zelus.eq) -> match eq.eq_desc with
    | EQder _ -> [eq]
    | EQand eqs | EQbefore eqs -> hybrid_equations_list eqs
    | EQreset (eqs, e) -> hybrid_equations_list eqs @ hybrid_equations_exp e
    | EQblock b -> hybrid_equations_block b
    | EQeq (_, e) | EQinit (_, e) | EQpluseq (_, e) -> hybrid_equations_exp e
    | EQnext (_, e, init) ->
        hybrid_equations_exp e @ List.concat_map hybrid_equations_exp (Option.to_list init)
    | EQemit (_, e) -> List.concat_map hybrid_equations_exp (Option.to_list e)
    | EQpresent (hs, other) ->
        List.concat_map (fun h -> hybrid_equations_condition h.Zelus.p_cond @
          hybrid_equations_block h.p_body) hs @
        List.concat_map hybrid_equations_block (Option.to_list other)
    | EQmatch (_, e, hs) -> hybrid_equations_exp e @
        List.concat_map (fun h -> hybrid_equations_block h.Zelus.m_body) hs
    | EQautomaton (_, hs, initial) ->
        List.concat_map hybrid_equations_state hs @
        List.concat_map hybrid_equations_state_exp (Option.to_list initial)
    | EQautomatonRef (_, _, hs, initial, _) ->
        List.concat_map (fun h -> hybrid_equations_state h.Zelus.sha_handler) hs @
        List.concat_map hybrid_equations_state_exp (Option.to_list initial)
    | EQforall h -> hybrid_equations_block h.for_body) eqs
and hybrid_equations_block (b : Zelus.eq list Zelus.block) =
  List.concat_map (fun l -> hybrid_equations_list l.Zelus.l_eq) b.b_locals @
  hybrid_equations_list b.b_body
and hybrid_equations_condition (c : Zelus.scondpat) =
  match c.desc with
  | Zelus.Econdand (a, b) | Zelus.Econdor (a, b) ->
      hybrid_equations_condition a @ hybrid_equations_condition b
  | Zelus.Econdexp e | Zelus.Econdpat (e, _) -> hybrid_equations_exp e
  | Zelus.Econdon (c, e) -> hybrid_equations_condition c @ hybrid_equations_exp e
and hybrid_equations_state (s : Zelus.state_handler) =
  hybrid_equations_block s.s_body @ List.concat_map (fun (e : Zelus.escape) ->
    hybrid_equations_condition e.e_cond @
    List.concat_map hybrid_equations_block (Option.to_list e.e_block) @
    hybrid_equations_state_exp e.e_next_state) s.s_trans
and hybrid_equations_state_exp (s : Zelus.state_exp) =
  match s.desc with
  | Zelus.Estate0 _ -> []
  | Zelus.Estate1 (_, es) -> List.concat_map hybrid_equations_exp es

let has_annotated_hybrid eqs = List.exists (fun eq -> eq.Zelus.eq_der_type <> None) eqs

let rec validate_hybrid_placement (e : Zelus.exp) =
  let unsupported eqs =
    if has_annotated_hybrid eqs then
      failwith "T-DER-FIN: annotated derivatives must occur in a top-level let/where equation group" in
  match e.e_desc with
  | Zelus.Elet (l, body) ->
      List.iter (fun (eq : Zelus.eq) -> match eq.eq_desc with
        | EQder _ -> ()
        | _ -> unsupported (hybrid_equations_list [eq]))
        (flatten_equation_group l.l_eq);
      validate_hybrid_placement body
  | Zelus.Eseq (a, b) -> validate_hybrid_placement a; validate_hybrid_placement b
  | _ -> unsupported (hybrid_equations_exp e)
    
    

(* Convert a plain base type into {v:Base | true} *)
let refine_true_of_base (base_name:string) : Zparsetree.type_expression =
  mk_type (Zparsetree.Erefinement
             ( ("v",
                mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base_name), []))),
               e_true))

(* Normalize a Zelus refinement type to ZPT and NF (phi && X psi) *)
let to_nf_refine (t:Zelus.type_expression) : Zparsetree.type_expression =
  match t.desc with
  | Zelus.Erefinement ((vb, base_ty), pred_zls) ->
      let base_zpt = to_zpt_type base_ty in
      let pred_nf  = zls_pred_to_nf ~binder:vb pred_zls in
      mk_type (Zparsetree.Erefinement ((vb, base_zpt), pred_nf))
  | Zelus.Etypeconstr (Name b, []) ->
      refine_true_of_base b
  | Zelus.Erefinementlabeledtuple (_fields, _pred) ->
      (* handled in tuple installer below *)
      failwith "to_nf_refine: labeled tuple seen in scalar position"
  | _ ->
      failwith "to_nf_refine: unsupported argument type"




(* Previous version of add_annotated_arg_to_env *)
(* let add_annotated_arg_to_env (p : Zelus.pattern) : unit =
  match p.p_desc with
  | Zelus.Etypeconstraintpat (bp, ann_ty) ->
      (* extract the binder name from the (possibly wrapped) base pattern *)
      let x = zelus_var_name_of_pat bp in
      (* convert annotation to ZPT and normalize predicate to our NF *)
      let ann_zpt = to_zpt_type ann_ty in
      let ann_zpt_nf =
        match ann_ty.desc, ann_zpt.desc with
        | Zelus.Erefinement ((_vb_z, _base_z), pred_z), Zparsetree.Erefinement ((vb, base_zpt), _pred_zpt) ->
            let pred_nf = zls_pred_to_nf ~binder:vb pred_z in
            mk_type (Zparsetree.Erefinement ((vb, base_zpt), pred_nf))
        | _ ->
            (* not a refinement (e.g., plain base type); install as-is *)
            ann_zpt
      in
      add_binding x ann_zpt_nf
  | _ ->
      () *)

(* Added code *)
let rec add_annotated_arg_to_env (p : Zelus.pattern) : unit =
  match p.p_desc with
  | Zelus.Etuplepat ps ->
      List.iter add_annotated_arg_to_env ps
  | Zelus.Etypeconstraintpat (bp, ann_ty) ->
      (match bp.p_desc with
       | Zelus.Etuplepat _ ->
           ()  (* annotation globale sur un tuple : voir la réponse précédente *)
       | _ ->
           let x = zelus_var_name_of_pat bp in
           let ann_zpt = to_zpt_type ann_ty in
           let ann_zpt_nf =
             match ann_ty.desc, ann_zpt.desc with
             | Zelus.Erefinement ((_vb_z, _base_z), pred_z),
               Zparsetree.Erefinement ((vb, base_zpt), _pred_zpt) ->
                 let pred_nf = zls_pred_to_nf ~binder:vb pred_z in
                 mk_type (Zparsetree.Erefinement ((vb, base_zpt), pred_nf))
             | _ -> ann_zpt
           in
           add_binding x ann_zpt_nf)
  | _ -> ()  


  let with_env_snapshot (f : unit -> unit) : unit =
    let saved = !gamma in
    let saved1 = !gamma1 in
    match f () with
    | () -> gamma := saved; gamma1 := saved1
    | exception ex -> gamma := saved; gamma1 := saved1; raise ex



let tuple_refine_parts (ann_zpt : Zparsetree.type_expression)
    : (string list * string list * Zparsetree.exp) =
    match ann_zpt.desc with
    | Zparsetree.Erefinementlabeledtuple (fields, phi) ->
        let bvars =
          List.map fst fields in
        let bases =
          List.map (fun (_n, ty) ->
            match ty.desc with
            | Zparsetree.Etypeconstr (Name b, []) -> b
            | _ -> failwith "Return tuple: each base must be Etypeconstr(Name,[])"
          ) fields
        in
        (bvars, bases, phi)
    | _ -> failwith "Return tuple: expected labeled-tuple refinement"

let install_tuple_component_ghosts ~(bvars:string list) ~(bases:string list) (es: Zelus.exp list)
  : unit =
  List.iteri (fun i ei ->
    let bi   = List.nth bvars i in
    let base = List.nth bases i in
    let ei_z = { Zparsetree.desc = vc_gen_expression ei; loc = dummy_loc } in
    let ty_i = singleton_with ~binder:bi ei_z base in
    add_binding bi ty_i
  ) es

let check_return_tuple_plain
  ~(fname:string)
  (ret_ann_zelus : Zelus.type_expression)
  (e_tuple        : Zelus.exp list)
  : unit =
  let ann_zpt = to_zpt_type ret_ann_zelus in
  let (bvars, bases, phi) = tuple_refine_parts ann_zpt in
  let ar = List.length e_tuple in
  if ar <> List.length bvars || ar <> List.length bases
  then failwith "Return tuple: arity mismatch";

  (* 1) Per-component ghosts vi = ei *)
  install_tuple_component_ghosts ~bvars ~bases e_tuple;

  (* 2) One NF check on the last component against phi  *)
  let k      = ar - 1 in
  let bk     = List.nth bvars k in
  let base_k = List.nth bases k in
  let ek     = List.nth e_tuple k in
  let lhs_nf = nf_eq_v_rhs ek bk in
  let rhs_nf = zpt_pred_to_nf ~binder:bk phi in
  let ok =
    nf_match_and_check ~cid:5 ~name:(fname ^ ":ret-tuple") ~binder:bk ~base:base_k lhs_nf rhs_nf
  in
  if not ok then
    failwith "Liquid type error: tuple return does not satisfy its annotated refinement"

  
let check_return ~(fname:string)
                   ~(ret_binder:string)
                   ~(ret_base:string)
                   ~(ret_pred:Zelus.exp)
                   (e:Zelus.exp)
                   (ret_ann_zelus:Zelus.type_expression) : unit =

  (* [ret_binder] as passed in is the source-declared binder; every check below
     runs over the canonical [value_var], so keep the declared name only for
     canonicalizing the annotation itself. *)
  let declared_binder = ret_binder in
  let ret_binder = value_var in
    debug_nf_synth_lhs ~base:ret_base e;
  (* An unannotated node return carries the placeholder base [emptytype];
     there is no refinement obligation on the return in that case. *)
  if String.lowercase_ascii ret_base = "emptytype" then ()
  else
  match ret_ann_zelus.desc with
  (* ---- TUPLE RETURN ---- *)
  | Zelus.Erefinementlabeledtuple (_fields, _phi_zls) -> (
    debug "inside the tuple return check";
      match e.e_desc with
      | Zelus.Etuple es ->
          check_return_tuple_plain ~fname ret_ann_zelus es
      | _ ->
          failwith "Return tuple: expected a tuple, tuple fby tuple, or tuple ITE"
    )

  | _ ->(
    match e.e_desc with 
    | Zelus.Eop (Zelus.Eifthenelse, i :: t :: el :: []) ->
      let lhs_then =
        singleton_type_of_const { desc = vc_gen_expression t;  loc = dummy_loc } ret_base
      in
      let lhs_else =
        singleton_type_of_const { desc = vc_gen_expression el; loc = dummy_loc } ret_base
      in
      let phi =
        canon_declared_pred ~declared:declared_binder
          { desc = vc_gen_expression ret_pred; loc = dummy_loc }
      in
      let base_ty =
        mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii ret_base), []))
      in
      let rhs_then =
        mk_type (Zparsetree.Erefinement
                   ((ret_binder, base_ty),
                    mk_app (mk_var "=>")
                      [ { desc = vc_gen_expression i; loc = dummy_loc }
                      ; phi ]))
      in
      let rhs_else =
        mk_type (Zparsetree.Erefinement
                   ((ret_binder, base_ty),
                    mk_app (mk_var "=>")
                      [ mk_app (mk_var "not") [ { desc = vc_gen_expression i; loc = dummy_loc } ]
                      ; phi ]))
      in
      let ok_then = run_fq fname lhs_then rhs_then in
      let ok_else = run_fq fname lhs_else rhs_else in
      if ok_then && ok_else then ()
      else failwith (Printf.sprintf "Liquid type error: %s (return ITE) does not satisfy its annotation" fname)
      
      | Zelus.Eop (Zelus.Efby, e1 :: e2 :: []) ->
        (* Build LHS NF: v = e1  &&  X(G(M(v = e2))) *)
        let v_eq_e1 =
          mk_eq (mk_v ()) { desc = vc_gen_expression e1; loc = dummy_loc }
        in
        let v_eq_e2 =
          mk_eq (mk_v ()) { desc = vc_gen_expression e2; loc = dummy_loc }
        in
        let lhs_nf = mk_and v_eq_e1 (mk_X (mk_G ( v_eq_e2))) in
  
        (* Normalize the annotated return predicate once *)
        let rhs_pred_nf = zls_pred_to_nf ~binder:declared_binder ret_pred in
  
        (* NF-aware check: compares heads, then strips x/g/m on the “later” side *)
        let ok_nf =
          nf_match_and_check
            ~cid:5 ~name:fname ~binder:ret_binder ~base:ret_base
            lhs_nf rhs_pred_nf
        in
        if ok_nf then ()
        else
          failwith (Printf.sprintf
            "Liquid type error: %s (return fby) does not satisfy its annotation" fname)
  
      | _ ->(
        (* Normalize the declared return annotation once to NF:  && X  *)
        let ann_nf = zls_pred_to_nf ~binder:declared_binder ret_pred in

        (* ALIAS FAST-PATH: if the returned expression is a variable already in _nf,
          compare its NF directly to ann_nf; do NOT synthesize v=e && X(G(v=e)). *)
        begin match rhs_var_name e with
        | Some y -> (
          match find_binding y with
          | Some rhs_ty ->
              (* Normalize the body variable's stored predicate to NF (phi &&
                 nxt(globally psi)) *before* matching. Automaton variables are
                 stored raw (e.g. `globally P`), and split_nf cannot decompose a
                 bare temporal head — it would treat `globally P` as the whole
                 "now" part and try to prove `globally P => P`, which fails since
                 `globally` is uninterpreted. *)
              let (rhs_nf, rhs_base) = pred_nf_of_gamma_ty rhs_ty in
                if String.lowercase_ascii rhs_base
                  <> String.lowercase_ascii ret_base
                then failwith "Return base mismatch between body variable and annotation";
                let ok =
                  nf_match_and_check
                    ~cid:5 ~name:(fname ^ ":ret-alias")
                    ~binder:ret_binder ~base:ret_base
                    rhs_nf ann_nf
                in
                if ok then ()
                else
                  failwith (Printf.sprintf
                    "Liquid type error: %s return alias does not satisfy its annotation" fname)
            | None ->
                (* Variable not found in _nf; fall back to synthesizing *)
                let v_eq = mk_eq (mk_v ()) { desc = vc_gen_expression e; loc = dummy_loc } in
                let lhs_nf = mk_and v_eq (mk_X (mk_G v_eq)) in
                let ok_nf =
                  nf_match_and_check
                    ~cid:5 ~name:fname ~binder:ret_binder ~base:ret_base
                    lhs_nf ann_nf
                in
                if ok_nf then () else
                  failwith (Printf.sprintf
                    "Liquid type error: %s does not satisfy its return annotation" fname)
          )
        | None ->
            let v_eq = mk_eq (mk_v ()) { desc = vc_gen_expression e; loc = dummy_loc } in
            let lhs_nf = mk_and v_eq (mk_X (mk_G v_eq)) in
            let ok_nf =
              nf_match_and_check
                ~cid:5 ~name:fname ~binder:ret_binder ~base:ret_base
                lhs_nf ann_nf
            in
            if ok_nf then () else
              failwith (Printf.sprintf
                "Liquid type error: %s does not satisfy its return annotation" fname)
        end))

      
  let rec check_fun_body ~(fname:string)
                         ~(ret_binder:string)
                         ~(ret_base:string)
                         ~(ret_pred:Zelus.exp)
                         (e:Zelus.exp) 
                         rettype : unit =
    match e.e_desc with
    | Zelus.Elet (l_block, r_exp) ->
        with_env_snapshot (fun () ->
          (* Seed [init_table] and the [last_*] ghosts from the block's own
             declarations before checking any equation: a [rec] block is
             unordered, so [last y] may be read before [y] is bound. *)
          preload_block_lasts (flatten_equation_group l_block.l_eq);
          (* handle “let ... and ... and ...” *)
          process_equation_group l_block.l_eq;
          (* continue into the body; handles further nested lets too *)
          check_fun_body ~fname ~ret_binder ~ret_base ~ret_pred r_exp rettype
        )
  
    | Zelus.Eseq (e1, e2) ->
        let rec process_lets_only (e:Zelus.exp) =
          match e.e_desc with
          | Zelus.Elet (l_block, r_exp) ->
              with_env_snapshot (fun () ->
                preload_block_lasts (flatten_equation_group l_block.l_eq);
                process_equation_group l_block.l_eq;
                process_lets_only r_exp)
          | Zelus.Eseq (a,b) -> process_lets_only a; process_lets_only b
          | _ -> ()
        in
        process_lets_only e1;
        check_fun_body ~fname ~ret_binder ~ret_base ~ret_pred e2 rettype

  
    | _ ->
        if has_annotated_hybrid (hybrid_equations_exp e) then
          failwith "T-DER-FIN: annotated derivatives must occur in a top-level let/where equation group";
        check_return ~fname ~ret_binder ~ret_base ~ret_pred e rettype
  


      
(* Top-level values do not change with time. Their verified head remains true
   at every instant, even when the source annotation omits [globally]. Keep
   that fact in the invariant as well, so later call preconditions can use it. *)
let add_constant_binding name ty =
  match ty.desc with
  | Zparsetree.Erefinement (binding, pred) ->
      let head = environment_pred ~later:false pred in
      let tail = environment_pred ~later:true pred in
      let invariant =
        if is_true tail || Pprint.string_of_expr head = Pprint.string_of_expr tail
        then head else mk_and head tail in
      add_binding name
        { ty with desc = Zparsetree.Erefinement
            (binding, mk_and head (mk_X (mk_G invariant))) }
  | _ -> add_binding name ty

let rec implementation (impl : Zelus.implementation_desc Zelus.localized) =
  match impl.desc with
  | Zelus.Econstdecl (id, rhs_ty, _is_static, e) -> (
    match e.e_desc with
    | Zelus.Eop (Zelus.Eifthenelse, i :: t_then :: t_else :: []) ->
      (* rhs_ty is known to be a refinement here *)
      begin match rhs_ty.Zelus.desc with
      | Zelus.Erefinement ((v, base_ty), ann_pred) ->
          begin match base_ty.desc with
          | Zelus.Etypeconstr (Name base_name, []) ->
              (* Guard-first NF ITE check. [v] is the source-declared binder;
                 [ann_nf] is canonicalized to [value_var] by [zls_pred_to_nf]. *)
              let ann_nf = zls_pred_to_nf ~binder:v ann_pred in
              let ok = ite_check_via_nf
                          (* top-level constant: no equation, so no [last] *)
                          ~last_t0:false
                          ~name:id
                          ~binder:value_var
                          ~base:base_name
                          ~ann_nf
                          ~cond:i ~t_then ~t_else in
              if ok then
                (* Install normalized annotation in env *)
                let base_ty_zpt =
                  mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii base_name), []))
                in
                let rhs_ty_zpt =
                  { desc = Zparsetree.Erefinement ((value_var, base_ty_zpt), ann_nf); loc = dummy_loc }
                in
                add_constant_binding id rhs_ty_zpt
              else
                failwith (Printf.sprintf "Liquid type error: const %s (ITE) violates its annotation" id)
          | _ -> failwith "Not a Etypeconstr"
          end
      | _ -> failwith "Not a refinement"
        end
      | _ -> 
        (debug (Printf.sprintf "id %s" id);
        match rhs_ty.desc with
        | Zelus.Erefinement((v, base_ty), pred) ->
          debug_nf "constdecl" ~binder:v pred;
          let base =
            match base_ty.desc with
            | Zelus.Etypeconstr (Name b, []) -> b
            | _ -> failwith "Not a Etypeconstr"
          in
          let rhs_pred_nf : Zparsetree.exp = zls_pred_to_nf ~binder:v pred in
          let v_eq = mk_eq (mk_v ()) { desc = vc_gen_expression e; loc = dummy_loc } in
          let lhs_nf = mk_and v_eq (mk_X (mk_G v_eq))
          in
          let ok_nf =
            nf_match_and_check
              ~cid:5 ~name:id ~binder:"v" ~base:base
              lhs_nf rhs_pred_nf
          in
          if ok_nf then (
            let rhs_ty_zpt =
              { desc =
                  Zparsetree.Erefinement
                    ( ("v", { desc = Zparsetree.Etypeconstr (Name (String.lowercase_ascii base), []); loc = dummy_loc })
                    , rhs_pred_nf);
                loc = dummy_loc }
            in
            add_constant_binding id rhs_ty_zpt
          ) else ((
          match base_ty.desc with 
            | Zelus.Etypefun(a, b, arg, out) -> (
              match arg.desc with
              | Zelus.Etypeconstr(Name base, []) -> (
                match out.desc with
                  |Zelus.Etypeconstr(Name base_out, []) -> (
                    match pred.e_desc with
                    | Zelus.Eglobal(_)-> process_bool_fun id v base base_out pred.e_desc e (to_zpt_kind a) (zident_opt_to_string_opt b) 
                    | Zelus.Econst(Ebool(_)) -> process_bool_fun id v base base_out pred.e_desc e (to_zpt_kind a) (zident_opt_to_string_opt b) 
                    | _ -> failwith (Printf.sprintf "Not an Eapp"))
              | _ -> failwith (Printf.sprintf "Not handling function types for now")))
            | Zelus.Etypeconstr(Name base, []) ->
              match pred.e_desc with
                | Zelus.Eapp({ app_inline = bool1; app_statefull = bool2 },
                { e_desc = Zelus.Eglobal{lname = (Name op)}; _ },
                list) -> process_and_run ~name:id ~v ~base:base ~op list  ~e
                | Zelus.Eop(op,exp_list) -> (
                  match op with 
                    | Zelus.Eifthenelse -> failwith (Printf.sprintf "Not handling ifthenelse for now")
                    | _ -> failwith (Printf.sprintf "Not handling this Eop for now inside implementation")
                )
                | Zelus.Eglobal(_)-> process_bool id v base pred.e_desc e
                | Zelus.Econst(Ebool(_)) -> process_bool id v base pred.e_desc e
                | _ -> failwith (Printf.sprintf "Not an Eapp")
            | _ -> failwith (Printf.sprintf "Not an Etypeconstr")))
        | Etypetuple(_) -> failwith (Printf.sprintf "Not handling Etypetuple for now")
        | Erefinementlabeledtuple((x::xs, pred)) -> failwith (Printf.sprintf "Not handling Erefinementlabeledtuple for now")
        | _ ->
            failwith (Printf.sprintf "Not a refinement type")
        ))
        | Efundecl(n, { f_kind = k; f_atomic = is_atomic; f_args = p_list;
                f_body = f_body; f_loc = loc; f_retrefine = rettype }) ->
            debug (Printf.sprintf "Efundecl %s\n" n);
            debug (Printf.sprintf "# of Arguments: %d\n" (List.length p_list));

            let hybrid_eqs = hybrid_equations_exp f_body in
            if has_annotated_hybrid hybrid_eqs && List.length hybrid_eqs <> 1 then
              failwith "T-DER-FIN: this implementation supports one derivative group per function; combine coupled states in a tuple";
            if has_annotated_hybrid hybrid_eqs then validate_hybrid_placement f_body;
            if n = "main" && not (has_annotated_hybrid hybrid_eqs) then (
              debug "skipping main function";
              debug "\027[32mProgram is well-typed: all generated fixpoint checks are safe.\027[0m";
            ) else (
              (* Parse declared return refinement exactly like before *)
              let saved_gamma   = !gamma in
              let saved_gamma1 = !gamma1 in
              (* [is_tuple_ret]: a labeled-tuple return predicate mentions ALL
                 component binders at once, so it has no single value variable to
                 canonicalize to — renaming just the head component's binder would
                 corrupt it. Those returns keep their declared binders and are
                 checked by [check_return_tuple_plain]. *)
              let (ret_pred_exp, ret_binder, ret_base_ty, is_tuple_ret) =
                match rettype.desc with
                | Zelus.Erefinement ((vret, tbase), pred) ->
                    debug_nf "ret" ~binder:vret pred;
                    (pred, vret, tbase, false)
                | Zelus.Erefinementlabeledtuple (t_list, e) ->
                    (List.iter (fun (nm, _ty) -> debug_nf_raw "ret-tuple" ~binder:nm e) t_list;
                    (e, (fst (List.hd t_list)), (snd (List.hd t_list)), true))
                | _ -> failwith "Not a refinement type in the return type"
              in

              let ret_base =
                match ret_base_ty.desc with
                | Zelus.Etypeconstr (Name b, []) -> b
                | _ -> failwith "Return base is not an Etypeconstr(Name,[])"
              in

              List.iter add_annotated_arg_to_env p_list;

              (* Check the function body against the declared return refinement *)
              check_fun_body n ret_binder ret_base ret_pred_exp f_body rettype;

              let base_ty =
                mk_type (Zparsetree.Etypeconstr (Name (String.lowercase_ascii ret_base), []))
              in
              let ret_pred_nf =
                (* Passing [value_var] makes the canonicalizing rename a no-op,
                   which is what a multi-binder tuple predicate needs. *)
                zls_pred_to_nf
                  ~binder:(if is_tuple_ret then value_var else ret_binder)
                  ret_pred_exp
              in
              let fun_as_value_ty =
                mk_type (Zparsetree.Erefinement (("v", base_ty), ret_pred_nf))
              in
              add_binding n fun_as_value_ty;
              gamma   := saved_gamma;
              gamma1 := saved_gamma1; 
              
              (* Previous version *)
              (* let params_sig =
                List.filter_map param_from_pattern p_list
              in *)
              (* Added code *)
              let params_sig =
                List.filter_map param_from_pattern (List.concat_map pat_leaves p_list)
              in
              let sig_entry = {
                params     = params_sig;
                (* [ret_nf] came out of [zls_pred_to_nf], so it is over
                   [value_var] whatever the source called its binder — except for
                   a tuple return, which keeps its declared component binders. *)
                ret_binder = (if is_tuple_ret then ret_binder else value_var);
                ret_base   = ret_base;
                ret_nf     = ret_pred_nf;
              } in
              Hashtbl.replace fun_sigs n sig_entry;
            )


  | _ ->
      failwith (Printf.sprintf "Not a Econstdcl")


let implementation_list ff (impl_list: Zelus.implementation_desc Zelus.localized list) : Zelus.implementation_desc Zelus.localized list  =
  List.iter implementation impl_list;
  impl_list
