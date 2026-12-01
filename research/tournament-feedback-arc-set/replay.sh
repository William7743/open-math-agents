#!/usr/bin/env bash
# Run with the pinned Lean/Lake on PATH and FormalConjectures' Mathlib cache installed.
set -euo pipefail
if (( $# != 4 )); then
  echo "Usage: bash replay.sh FORMAL_CONJECTURES OMA_STATEMENT_LEAN PROPOSED_R1_LEAN NEW_OUTPUT" >&2
  exit 2
fi
pkg=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "$1" && pwd)
stmt=$(realpath "$2")
proposal=$(realpath "$3")
mkdir "$4"
out=$(cd "$4" && pwd)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$fc/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
cd "$fc"
lean --version | tee "$out/LeanVersion.txt"
grep -q 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 "$out/LeanVersion.txt"
raw=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out/lib:$(echo "$raw" | tr : '\n' | grep -Fxv "$fc/.lake/build/lib/lean" | paste -sd : -)"
cd "$out"
mkdir -p {lib/,}{OMAStatements,OMAReductions}
s=OMAStatements/S_opg_ptas_for_feedback_arc_set_in_tournaments
r=OMAReductions/R_opg_ptas_for_feedback_arc_set_in_tournaments_R1
sed 's/\r$//' "$stmt" > "$s.lean"
sed 's/\r$//' "$proposal" > "$r.lean"
test "$(git hash-object "$s.lean")" = 891a767f7d52f8d14dfd948b8cf704ed24476278
test "$(git hash-object "$r.lean")" = b97de2eb3fa9ec3e03bbcc3b3ab60b98ec7338b0
lean -o "lib/$s.olean" "$s.lean" > prerequisite.log
for m in PTASDegree PTASDescent PTASMoves PTASLocal PTASExample PTASTable PTASHeader PTASFinite PTASBounded PTASCheck; do
  cp "$pkg/$m.lean" .
  lean -DwarningAsError=true -o "lib/$m.olean" "$m.lean" | tee -a Results.log
done
lean -o "lib/$r.olean" "$r.lean" >> prerequisite.log
cp "$pkg/PTASIntegration.lean" .
lean -DwarningAsError=true -o lib/PTASIntegration.olean PTASIntegration.lean | tee -a Results.log
grep -Fxq '(#[362, 436, 205, 20, 1], 1410)' Results.log
for theorem in PTASLocal.rank_spec PTASExample.local_gap PTASHeader.strips_accuracy PTASBounded.bounded_main PTASIntegration.h1_of_runs; do
  grep -Fxq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" Results.log
done
