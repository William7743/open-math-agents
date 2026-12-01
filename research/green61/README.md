# Additive bases for the first squares

Green's Problem 61 asks how small a set A of natural numbers can be if A+A contains the first n positive squares. The parent step asks whether every such A has at least n^(1−ε) elements for all sufficiently large n and every ε>0. [Problem statement and literature](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf).

## An equivalent triangular-number problem

Write T_i=i(i+1)/2 and restrict first to the odd squares (2i+1)² with 2i+1≤n. Every representation uses one even and one odd summand. Send the even summand a to floor(a/8) and the odd summand c to floor((c+6)/8). Since their sum is 8T_i+1, the images sum to T_i. Conversely a pair of sets B,C representing all these triangular numbers produces an odd-square basis 8B ∪ (8C+1). The two constructions give the same optimal cardinality budget in both problems. See GreenTriangle.budget_iff.

Every positive square is an odd square times a power of four. Taking the union of the corresponding dilates costs at most a factor of 1+floor(log₂ n), which can be absorbed into the arbitrary exponent loss. GreenTransfer.exact_frontier proves the equivalence for all squares.

Discard elements from B and C while retaining coverage until every deletion loses a target. Partition the triangular targets into those with exactly one representation and those with multiple representations. The two proposed steps bound each class by n^δ (|B|+|C|) for every fixed δ>0. Adding the bounds and absorbing constants gives the parent. Conversely, the parent implies the same bound even for *any* subset of these targets. See GreenReduction.main (in the OMA namespace) and GreenReverse.exact_reduction. Both counting bounds remain open. GreenMini.py exhaustively checks individual deletions in two six-target examples with the same side sizes and different representation counts.

## The known two-thirds bound

GreenEstimate.finite_bound gives n² ≤ |A|³(1+T) when each positive integer up to n² has at most T positive divisors. Two different shifts y,z have at most τ(|z−y|) common neighbors x for which x+y and x+z are squares, by factoring their difference. Counting pairs of neighbors and using the subpower divisor estimate gives GreenLower.two_thirds, the lower bound n^(2/3−ε). This is a formalization of a known exponent.

## Replay

Use formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with its pinned Lean 4.33.1 and the project's merged module OMAReductions.R_Green61_green_61_R1 built. From that checkout set SRC to this directory and run the commands below. The project checker verdict for the single reduction and the replay output are included alongside the sources.

```bash
set -eu
mkdir -p "$SRC/lib"
lake env bash -ec 'cd "$1"; export LEAN_PATH="$1/lib:$LEAN_PATH"
for m in GreenRows GreenCommon GreenWedge GreenTau GreenEstimate GreenExponent GreenLower GreenTriangle GreenLift GreenLogLoss GreenTransfer GreenPrivate GreenReduction GreenReverse; do
  lean -DwarningAsError=true -o "lib/$m.olean" "$m.lean"
done' bash "$(realpath "$SRC")"
python3 "$SRC/GreenMini.py"
```