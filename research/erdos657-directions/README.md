# Mixed pairs of equal-length edges in Erdős problem 657

Let $A$ be an isosceles-free set of $n$ points in fixed Euclidean dimension. For each distance $d$, partition the oriented edges of length $d$ by their displacement vectors up to sign. The upstream problem asks whether the total number of ordered pairs of edges from different classes is $o(n^3)$. [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/reductions/Erdos657.erdos_657.variants.higher_dim.R1.lean)

The reduction proves an equivalent question. Fix $k\ge2$ and a positive integer $u$. Count the distances that admit two families of at least $n/u$ oriented edges each, with no direction occurring in both families. Must this count be $o(n)$? The estimate is required uniformly over the noncollinear isosceles-free sets of size $n$ in dimension $k$. This geometric question remains open.

For the forward implication, each such distance contributes at least $$n/u$^2$ mixed pairs. For the reverse implication, a distance occurs on at most $n$ oriented edges, since each starting vertex has at most one endpoint at that distance. If all but $s$ edges have one direction, every mixed pair uses an exceptional edge, giving at most $2s$ times the number of edges at this distance. The sum of the edge counts over all distances is $n(n-1)$. The remaining distances each admit two large families, so their number is controlled by the geometric condition. For a collinear configuration in any dimension, equal-length segments have the same displacement up to sign and the mixed count is zero.

The partition step has a standalone Lean proof. If at least $n/u$ edges remain outside each individual direction class, one can find two families of at least $n/(3u)$ edges sharing no direction. Use one large class and its complement if possible. Otherwise take a union of classes of minimum size that reaches the smaller threshold. Removing one class puts it below that threshold, which bounds the union's size and leaves enough edges outside it.

For example, the four corners of a 1-by-2 rectangle form an isosceles-free set. At the diagonal length, the two orientations of one diagonal and the two of the other give two families of size two with disjoint directions. At either side length all edges belong to one direction class.

## Lean files

- `OMAReductions/R_Erdos657_erdos_657_variants_higher_dim_R1_H2_R1.lean` proves the reduction, its converse `sparse_of_energy`, the identity for collinear configurations `collinear_energy_zero`, and the one-dimensional identity `line_energy_zero`.
- `DirectionCut.lean` proves the first hypothesis of this reduction and contains the finite partition lemma `DirectionCut.split_classes`.

Use Lean 4.33.1 with the upstream pinned FormalConjectures, Mathlib, and compiled upstream reduction `OMAReductions.R_Erdos657_erdos_657_variants_higher_dim_R1` on `LEAN_PATH`. In Bash, from this directory, run

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o OMAReductions/R_Erdos657_erdos_657_variants_higher_dim_R1_H2_R1.olean OMAReductions/R_Erdos657_erdos_657_variants_higher_dim_R1_H2_R1.lean &&
lean DirectionCut.lean
```
