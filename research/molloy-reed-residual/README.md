# Checking the residual Molloy–Reed total-coloring problem

The registered theorem asks for a constant C, independent of the finite simple graph G, such that χ″(G) ≤ Δ(G) + C. In the project's R3 reduction the third condition imposes that bound only on graphs that cannot be colored with three vertex colors, are noncomplete, and admit no proper separation after deleting a single vertex.

**The third condition alone is equivalent to the original theorem.** If C works for that restricted class, every finite simple graph G satisfies

    χ″(G) ≤ max(Δ(G) + 1, 5) + C.

This leaves the existence of C to be formalized. See [MRResidual.transfer and MRResidual.equivalent](MRResidual.lean).

## Embedding construction

For an input on n ≥ 1 vertices, form five copies of its vertex set. The original vertices form layer 0. At each index i, the four backup vertices in layers 1 through 4 form a clique. The original vertex at i has an edge to its layer-1 backup. It also gets an edge to its layer-2 backup if it is isolated in the input. Link consecutive indices along layers 3 and 4 to make two paths.

The backup clique rules out a three-coloring. The original vertex and its layer-3 backup are nonadjacent. When one vertex is deleted, at least one of the two paths is untouched. Surviving backup vertices can reach that path through their own cliques. If deletion separates an original vertex from its layer-1 backup, it can use its layer-2 backup if isolated, or go through an original neighbor otherwise. Each nonisolated original vertex gains one neighbor, and the maximum degree among backups is five. The original coloring is recovered by restriction to layer 0. [Construction](MRHost.lean) · [Degree calculation](MRHostDegree.lean) · [Deletion argument](MRHostCut.lean)

The extra degree for large Δ is optimal **for this type of embedding**. In a host of maximum degree at most q−1, a copy of the q-clique uses every incident neighbor slot. A noncomplete host satisfying the deletion condition cannot contain that copy when q ≥ 2. [MRHostSharp.lean](MRHostSharp.lean)

## Exact family within the restricted class

For m,s ≥ 1 the Cartesian product of the odd complete graph K_(2m+1) and the balanced complete bipartite graph K_(s,s) has total chromatic number exactly 2m+1+s. It satisfies all three R3 restrictions for m ≥ 2 and s ≥ 1. A clique coloring uses cyclic sums on edges and doubled labels on vertices; shifting that palette between layers colors the clique-direction edges. The bipartite-direction edges use a separate palette of s colors. A maximum-degree vertex and its incident edges require all 2m+1+s colors. [Product coloring](MRProduct.lean) · [Exact value](MRProductExample.lean) · [Verification of the restrictions](MRProductCore.lean)

## PR checks and replay

Two independently authored, pending submissions for the other R3 conditions passed the project checker at the heads recorded in [Verification.txt](Verification.txt). [R3.H1, PR 161253](https://github.com/lefttosolve2/open-math-agents/pull/161253) · [R3.H2, PR 161231](https://github.com/lefttosolve2/open-math-agents/pull/161231)

All ten research modules were checked in a fresh compilation directory on Lean 4.33.1. The formal-conjectures revision is 9097e2f90e66d2f6244209cb1c07f7120d17ec53, with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The proof reuses the pullback of a total coloring from [the merged R2 reduction](https://github.com/lefttosolve2/open-math-agents/blob/31c30ca6899c6dd1a66b267570edeed880b662a1/reductions/TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R2.lean) and the statements and palette inclusion from [the merged R3 reduction](https://github.com/lefttosolve2/open-math-agents/blob/31c30ca6899c6dd1a66b267570edeed880b662a1/reductions/TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R3.lean). The independent Python check enumerates every labeled input graph on one through five vertices and tests twenty explicit product palettes.

In Bash set fc to the absolute path of the pinned formal-conjectures checkout with FormalConjectures.Wikipedia.TotalColoringConjecture built. Set oma to an open-math-agents checkout containing commit 31c30ca6899c6dd1a66b267570edeed880b662a1. Run from this research directory.

```bash
set -euo pipefail
sha256sum -c Sources.sha256
d=$(mktemp -d)
mkdir -p "$d"/{lib/OMAReductions,OMAReductions}
cp ./*.lean ./MRCheck.py "$d/"
paths=$(cd "$fc" && lake env printenv LEAN_PATH)
leanbin=$(cd "$fc" && lake env which lean)
export LEAN_PATH="$d/lib:$paths"
cd "$d"
for id in TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R{2,3}; do
  f="OMAReductions/R_${id//./_}.lean"
  git -C "$oma" show "31c30ca6899c6dd1a66b267570edeed880b662a1:reductions/$id.lean" > "$f"
  "$leanbin" -o "lib/${f%.lean}.olean" "$f"
done
for m in MRHost MRHostDegree MRHostCut MRHostSharp MRResidual MRLocal MRClique MRProduct MRProductExample MRProductCore; do
  "$leanbin" -DwarningAsError=true -o "lib/$m.olean" "$m.lean"
done
python3 MRCheck.py
```
