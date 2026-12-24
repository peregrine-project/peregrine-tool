(* Checks the other direction, λ□ to λpure: each λ□ program NAME.ast of a
   directory is translated by peregrine lean-ir, and the extracted interpreter of
   theories/lambdapure/Eval.v runs the declaration pg_main of the output, which is
   the value of the main term. The file expected has lines

     NAME[+ATTRIBUTES][!] VALUE

   with the attribute file ATTRIBUTES.attr and, for !, the option
   --strict-verified. VALUE is the value of the program, or "error TEXT" for a
   program that the command must reject with a message that contains TEXT, or
   "warning TEXT => VALUE" when the command must also print a warning that
   contains TEXT; then the VALUE _ is any value. A warning that is not expected
   is an error.

   The entry of a lean-ir program is pg_main_apply, which applies pg_main to an
   argument; the main terms here are values, so the entry is replaced.

   usage: check.exe PEREGRINE DIR *)
open Peregrine.Caml_bytestring
module LambdaPure = Peregrine.LambdaPure
module ResultMonad = Peregrine.ResultMonad

let read f = In_channel.with_open_bin f In_channel.input_all

let fuel = Peregrine.Caml_nat.nat_of_caml_int 1_000_000

let after_prefix p s =
  let n = String.length p in
  if String.starts_with ~prefix:p s then Some (String.sub s n (String.length s - n)) else None

let contains text s =
  let n = String.length text in
  let rec go i = i + n <= String.length s && (String.sub s i n = text || go (i + 1)) in
  go 0

(* The position of [text] in [s] *)
let find text s =
  let n = String.length text in
  let rec go i = if i + n > String.length s then None else if String.sub s i n = text then Some i else go (i + 1) in
  go 0

type outcome = Rejected of string | Value of string * string   (* the warnings, the value *)

let run peregrine dir case =
  let strict = String.ends_with ~suffix:"!" case in
  let case = if strict then String.sub case 0 (String.length case - 1) else case in
  let name, attributes = match String.split_on_char '+' case with
    | [name; a] -> name, ["--attributes"; Filename.concat dir (a ^ ".attr")]
    | _ -> case, [] in
  let out = Filename.temp_file name ".sexp" in
  let log = Filename.temp_file name ".log" in
  let command =
    Filename.quote_command peregrine ~stdout:log ~stderr:log
      (["lean-ir"; "-o"; out; Filename.concat dir (name ^ ".ast")]
       @ attributes @ (if strict then ["--strict-verified"] else [])) in
  let code = Sys.command command in
  let messages = read log in
  let result =
    if code <> 0 then Rejected messages
    else
      let value =
        match after_prefix "(impure_program \"pg_main_apply\"" (read out) with
        | None -> "unexpected start of a lean-ir program"
        | Some rest ->
          match LambdaPure.lambdapure_eval fuel (bytestring_of_caml_string ("(impure_program \"pg_main\"" ^ rest)) with
          | ResultMonad.Ok (r, _) -> caml_string_of_bytestring r
          | ResultMonad.Err e -> "evaluation failed: " ^ caml_string_of_bytestring e in
      let warnings = String.split_on_char '\n' messages |> List.filter (String.starts_with ~prefix:"Warning: ") in
      Value (String.concat "\n" warnings, value) in
  Sys.remove out; Sys.remove log;
  result

let as_expected expected got =
  match after_prefix "error" expected, after_prefix "warning " expected, got with
  | Some text, _, Rejected m -> contains (String.trim text) m
  | Some _, _, Value _ -> false
  | None, Some rest, Value (w, v) ->
    (match find " => " rest with
     | Some i ->
       let value = String.sub rest (i + 4) (String.length rest - i - 4) in
       contains (String.sub rest 0 i) w && (value = "_" || v = value)
     | None -> false)
  | None, None, Value (w, v) -> w = "" && v = expected
  | None, _, Rejected _ -> false

let show = function
  | Rejected m -> "error " ^ m
  | Value ("", v) -> v
  | Value (w, v) -> "warning " ^ w ^ " => " ^ v

let () =
  let peregrine, dir = match Sys.argv with
    | [| _; p; d |] -> p, d
    | _ -> prerr_endline "usage: check.exe PEREGRINE DIR"; exit 2 in
  let lines = read (Filename.concat dir "expected") |> String.split_on_char '\n'
              |> List.filter (fun l -> l <> "" && l.[0] <> '#') in
  let bad = ref 0 in
  List.iter (fun l ->
    let i = String.index l ' ' in
    let case = String.sub l 0 i and expected = String.sub l (i + 1) (String.length l - i - 1) in
    let got = run peregrine dir case in
    if not (as_expected expected got) then begin
      incr bad;
      Printf.printf "%s: got %s\n  expected %s\n%!" case (show got) expected
    end) lines;
  Printf.printf "%d cases, %d not as expected\n" (List.length lines) !bad;
  exit (if !bad = 0 && lines <> [] then 0 else 1)
