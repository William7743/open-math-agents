#!/usr/bin/env bash
# Run with the pinned lean and lake on PATH and the FormalConjectures mathlib cache installed.
set -euo pipefail
if (( $# != 4 )); then
  echo "Usage: bash replay.sh FORMAL_CONJECTURES LATIN_SQUARES_SOURCE OMA_SOURCE NEW_OUTPUT" >&2
  exit 2
fi
pkg=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "$1" && pwd)
external=$(cd "$2" && pwd)
oma=$(cd "$3" && pwd)
mkdir "$4"
dst=$(cd "$4" && pwd)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$fc/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
cd "$fc"
lean --version | tee "$dst/LeanVersion.txt"
grep -q 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 "$dst/LeanVersion.txt"
mathpath=$(lake env printenv LEAN_PATH)
# Drop all prebuilt project modules, retaining only installed package math libraries.
filtered=$(echo "$mathpath" | tr : '\n' | grep -Fxv "$fc/.lake/build/lib/lean" | paste -sd : -)
cd "$dst"
mkdir -p src/{OMAStatements,OMAReductions} out/{OMAStatements,OMAReductions}
export LEAN_PATH="$dst/out:$filtered"
cd src
while read -r oid rel; do
  mkdir -p "$(dirname "$rel")"
  sed 's/\r$//' "$external/$rel" > "$rel"
  test "$(git hash-object --no-filters "$rel")" = "$oid"
done < "$pkg/UpstreamBlobs.txt"
python3 "$pkg/port.py"
printf 'import AlonTarsiOrders.Janssen\n#print axioms AlonTarsiOrders.alonTarsiEvenOdd_26_ne_zero\n' > Audit.lean
python3 "$pkg/build.py" "$dst/out" | tee "$dst/UpstreamAudit.log"
while read -r oid rel module; do
  sed 's/\r$//' "$oma/$rel" > "$module.lean"
  test "$(git hash-object --no-filters "$module.lean")" = "$oid"
  lean -o "$dst/out/$module.olean" "$module.lean"
done < "$pkg/OMABlobs.txt"
for module in SignedSum BridgeOfficial Latin26Prefix LatinOrderRange LatinFrontier; do
  cp "$pkg/$module.lean" .
  lean -DwarningAsError=true -o "$dst/out/$module.olean" "$module.lean" | tee -a "$dst/ResultAudit.log"
done
