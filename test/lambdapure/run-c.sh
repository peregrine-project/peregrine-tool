#!/bin/sh
# Compiles the λpure programs of test/lambdapure to C and WebAssembly, runs
# them, and compares the values with the expected results of the files.
# WebAssembly is left out, with a message, if Node.js is not installed.
#
# usage: run-c.sh [DIR...]     (default: test/lambdapure and its folder more)
# environment:
#   PEREGRINE       the peregrine binary (default: the one that dune builds)
#   C_RUNTIME_PATH  the folder of CertiRocq's C runtime, with gc_stack.c and
#                   prim_int63.c (default: asked of coqc)
#   CC              the C compiler (default: gcc)
#   NODE            Node.js (default: node)
#   JOBS            the number of programs at a time (default: 4)
#   WORK            a folder for the generated files (default: a new one)
set -eu

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
harness=$root/scripts/lambdapure-harness.py
CC=${CC:-gcc}
NODE=${NODE:-node}
WORK=${WORK:-$(mktemp -d)}
mkdir -p "$WORK"
WORK=$(cd "$WORK" && pwd)

# One program: run-c.sh --one FILE writes one line to FILE's result file.
if [ "${1:-}" = --one ]; then
  f=$2
  name=$(basename "$(dirname "$f")")_$(basename "$f" .sexp)
  b=$WORK/$name
  c=
  w="not run"
  python3 "$harness" expected "$f" > "$b.expected" || c="no expected result"
  if [ -z "$c" ]; then
    if ! "$PEREGRINE" lambdapure c "$f" -o "$b.c" -q > "$b.log" 2>&1; then c="peregrine fails"
    elif ! python3 "$harness" c "$f" "${b}_main.c" >> "$b.log" 2>&1; then c="no main program"
    elif ! "$CC" -o "$b.exe" -w -O2 -I"$C_RUNTIME_PATH" -I"$WORK" "$WORK/gc_stack.o" "$WORK/prim_int63.o" \
             "$b.c" "${b}_main.c" >> "$b.log" 2>&1; then c="$CC fails"
    elif ! timeout 120 "$b.exe" > "$b.out" 2>> "$b.log"; then c="the program fails"
    elif cmp -s "$b.out" "$b.expected"; then c=agree
    else c=differs
    fi
    if [ "$WASM" = 1 ]; then
      if ! "$PEREGRINE" lambdapure wasm "$f" -o "$b.wasm" -q >> "$b.log" 2>&1; then w="peregrine fails"
      elif ! python3 "$harness" js "$f" "$b.js" >> "$b.log" 2>&1; then w="no main program"
      elif ! timeout 120 "$NODE" "$b.js" "$b.wasm" > "$b.wasm.out" 2>> "$b.log"; then w="the program fails"
      elif cmp -s "$b.wasm.out" "$b.expected"; then w=agree
      else w=differs
      fi
    fi
  fi
  printf '%s|%s|%s\n' "$name" "$c" "$w" > "$b.result"
  exit 0
fi

if [ -z "${PEREGRINE:-}" ]; then
  (cd "$root" && dune build bin/main.exe)
  PEREGRINE=$root/_build/default/bin/main.exe
fi
if [ -z "${C_RUNTIME_PATH:-}" ]; then
  C_RUNTIME_PATH=$(coqc -where)/user-contrib/CertiRocq/Plugin/runtime
fi
for x in gc_stack.c prim_int63.c; do
  [ -f "$C_RUNTIME_PATH/$x" ] || { echo "run-c.sh: no $x in C_RUNTIME_PATH=$C_RUNTIME_PATH" >&2; exit 2; }
done
WASM=1
command -v "$NODE" > /dev/null 2>&1 || { WASM=0; echo "run-c.sh: no $NODE, the WebAssembly programs are not run"; }
export PEREGRINE C_RUNTIME_PATH CC NODE WORK WASM

"$CC" -c -w -O2 -I"$C_RUNTIME_PATH" -o "$WORK/gc_stack.o" "$C_RUNTIME_PATH/gc_stack.c"
"$CC" -c -w -O2 -I"$C_RUNTIME_PATH" -o "$WORK/prim_int63.o" "$C_RUNTIME_PATH/prim_int63.c"

[ $# -gt 0 ] || set -- "$here" "$here/more"
rm -f "$WORK"/*.result
find "$@" -maxdepth 1 -name '*.sexp' | sort > "$WORK/files"
xargs -P "${JOBS:-4}" -I '{}' sh "$here/run-c.sh" --one '{}' < "$WORK/files"

total=$(grep -c . "$WORK/files") || true
cat "$WORK"/*.result > "$WORK/results"
c=$(cut -d'|' -f2 "$WORK/results" | grep -cx agree) || true
w=$(cut -d'|' -f3 "$WORK/results" | grep -cx agree) || true
if [ "$WASM" = 1 ]; then grep -v '|agree|agree$' "$WORK/results" || true
else grep -v '|agree|not run$' "$WORK/results" || true; fi
echo "$total programs: C agrees on $c$([ "$WASM" = 0 ] || echo ", WebAssembly on $w") (files in $WORK)"
[ "$total" -gt 0 ] && [ "$c" = "$total" ] && { [ "$WASM" = 0 ] || [ "$w" = "$total" ]; }
