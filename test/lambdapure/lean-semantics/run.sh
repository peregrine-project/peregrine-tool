#!/bin/sh
# Compares the two definitions of the semantics of λpure: Eval.v (the extracted
# interpreter, check.exe) and the Lean interpreter LcnfProof.Impure of
# lean-to-lambdabox, on the programs of test/lambdapure and on the builtins.
#
# usage: run.sh LEAN_PACKAGE [WORKDIR]
#   LEAN_PACKAGE: the Lake package `proof` of lean-to-lambdabox, in which
#                 `lake build LcnfProof.Impure.Builtins` has been run
#   WORKDIR:      a folder for the generated programs (default: a new one)
# environment: LAKE (default: lake), DUNE (default: dune)
set -eu

[ $# -ge 1 ] || { echo "usage: run.sh LEAN_PACKAGE [WORKDIR]" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
tests=$(dirname "$here")
package=$1
work=${2:-$(mktemp -d)}
mkdir -p "$work/builtins"
work=$(cd "$work" && pwd)
compare() { (cd "$package" && ${LAKE:-lake} env lean --run "$here/Compare.lean" "$@"); }

cd "$tests/../.."
${DUNE:-dune} build test/lambdapure/check.exe
check=$PWD/_build/default/test/lambdapure/check.exe

status=0
echo "== the programs: Lean against the expected results"
compare agree "$tests" "$tests/more" || status=1
echo "== the programs: Eval.v against the expected results"
"$check" -eval-only "$tests" || status=1
"$check" -eval-only "$tests/more" || status=1
echo "== the builtins: results of Lean, run by Eval.v (programs in $work/builtins)"
compare builtins "$work/builtins" || status=1
"$check" -eval-only "$work/builtins" || status=1
exit $status
