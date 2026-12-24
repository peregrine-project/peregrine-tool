(* Checks the λpure programs of a directory without external tools: the
   extracted interpreter of theories/lambdapure/Eval.v agrees with the expected
   result of each file, disagrees when that result is changed, and the
   translation to λANF followed by CertiRocq's pipeline yields a C and a Wasm
   program, with every hypothesis of the correctness theorem satisfied.
   scripts/lambdapure-test.py also runs the C and Wasm programs.

   usage: check.exe [-eval-only] [-part I/N] DIR [PREFIX...]
   -eval-only: only the interpreter, not the translations;
   -part I/N: the I-th of N parts of the files, from 1;
   PREFIX: only the files with one of the prefixes *)
open Peregrine.Caml_bytestring
module LambdaPure = Peregrine.LambdaPure
module ConfigUtils = Peregrine.ConfigUtils
module ResultMonad = Peregrine.ResultMonad

let read f = In_channel.with_open_bin f In_channel.input_all

let fuel = Peregrine.Caml_nat.nat_of_caml_int 1_000_000

let config = {
  ConfigUtils.direct' = None; c_args' = None; o_level' = None;
  anf_conf' = None; prefix' = None; body_name' = None }

(* The file with its expected result replaced by one that no program has: the
   interpreter must report a difference. *)
let perturbed s =
  let key = "(expected " in
  let rec find i =
    if i < 0 then None
    else if String.sub s i (String.length key) = key then Some i
    else find (i - 1) in
  Option.map (fun i -> String.sub s 0 i ^ "(expected (pap \"no such result\" ())))")
    (find (String.length s - String.length key))

let err e = "error: " ^ caml_string_of_bytestring e

let eval s =
  match LambdaPure.lambdapure_eval fuel (bytestring_of_caml_string s) with
  | ResultMonad.Ok (_, true) -> "agree"
  | ResultMonad.Ok (r, false) -> "differs: " ^ caml_string_of_bytestring r
  | ResultMonad.Err e -> err e

(* With the hypotheses of the correctness theorem, Checks.lambdapure_run_correct;
   the run of the checked interpreter is computed with the C program only. *)
let compiles = function
  | ResultMonad.Ok ([], _) -> "compiles"
  | ResultMonad.Ok (w :: _, _) -> "warning: " ^ caml_string_of_bytestring w
  | ResultMonad.Err e -> err e

let () =
  let rec args eval_only part = function
    | "-eval-only" :: l -> args true part l
    | "-part" :: p :: l -> args eval_only (Scanf.sscanf p "%d/%d%!" (fun i n -> i, n)) l
    | d :: ps -> eval_only, part, d, ps
    | [] -> prerr_endline "usage: check.exe [-eval-only] [-part I/N] DIR [PREFIX...]"; exit 2 in
  let eval_only, (part, parts), dir, prefixes = args false (1, 1) (List.tl (Array.to_list Sys.argv)) in
  if part < 1 || part > parts then (prerr_endline "check.exe: no such part"; exit 2);
  let selected f =
    Filename.check_suffix f ".sexp"
    && (prefixes = [] || List.exists (fun p -> String.starts_with ~prefix:p f) prefixes) in
  let files = Sys.readdir dir |> Array.to_list |> List.filter selected |> List.sort compare
              |> List.filteri (fun i _ -> i mod parts = part - 1) in
  let bad = ref 0 in
  List.iter (fun f ->
    let s = read (Filename.concat dir f) in
    let ev = eval s in
    let control = match perturbed s with
      | None -> "no expected result"
      | Some s -> if String.starts_with ~prefix:"differs" (eval s) then "detected" else "missed" in
    let b = bytestring_of_caml_string s in
    let unless_eval_only f = if eval_only then "not run" else compiles (f ()) in
    let c = unless_eval_only (fun () -> LambdaPure.lambdapure_c config (Some fuel) b) in
    let w = unless_eval_only (fun () -> LambdaPure.lambdapure_wasm config None b) in
    let good = if eval_only then "not run" else "compiles" in
    if (ev, control, c, w) <> ("agree", "detected", good, good) then begin
      incr bad;
      Printf.printf "%s: eval %s | control %s | C %s | Wasm %s\n%!" f ev control c w
    end) files;
  Printf.printf "%d programs, %d not as expected\n" (List.length files) !bad;
  exit (if !bad = 0 && files <> [] then 0 else 1)
