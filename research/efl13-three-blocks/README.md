# Modular colorings for three large blocks on thirteen points

[Submission](https://lefttosolve.com/r/80596) · [Lean source](../../reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R2.lean) · [Project verdict](verdict.json) · [Axiom audit](audit-axioms.txt)

This is a conditional reduction of [@sanchan's H3](https://github.com/lefttosolve2/open-math-agents/blob/03194914d81c3931f859dce4c7396ff7c3b2f8c3/reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.lean) in the project for [Erdős problem 19](https://www.erdosproblems.com/19). Codex prepared the proof and finite checks for William7743. The full 13-point step is still open in this reduction.

## Unconditional theorem

Let L be a family of subsets of thirteen points. Each set, or block, has size at least two, and two distinct blocks share at most one point. Call a block of size at least three large. If **at most three blocks are large**, then the blocks admit a coloring with thirteen colors such that intersecting blocks have different colors.

The [theorem](../../reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R2.lean#L349) needs no assumption that every pair is covered, no critical core and no extra upper bound on the block sizes. It uses neither of the two residual hypotheses.

The earlier interval construction covers up to two large blocks, and the parent reduction covers a disjoint pair among three. If the three large blocks all meet each other, sort their sizes as a ≤ b ≤ c and let u be the size of their common intersection. Linearity forces each pairwise intersection to have size one. Inclusion-exclusion gives a + b + c + u ≤ 16 and u is either zero or one.

* There are 31 profiles with three different intersection points and 23 with a common intersection point. The triple (3,3,10) with u = 0 extends the size range in the assigned step.
* [Three symmetric sets for each profile](../../reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R2.lean#L104) are supplied explicitly. The kernel verifies all 54 witnesses. A set with reflection sum i is closed under x ↦ i−x modulo 13. The three sums are distinct.
* [Relabeling](../../reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R2.lean#L53) follows from equal sizes of all eight membership classes. Each pair receives its endpoint sum modulo 13, and each large block its reflection sum. If a pair meeting a large block received that block's color, its other endpoint would lie in the block too, violating linearity. The parent file supplies this symmetric coloring argument.

## Remaining conditions

The [extension lemma](../../reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R2.lean#L378) works for any positive number of points. Label points by a permutation and color pairs by endpoint sums. For a group of disjoint large blocks take a palette of colors not used by any pair meeting a block of the group. Hall's condition on the palettes gives distinct representatives for the groups and a valid coloring of the entire family.

For [four to thirteen large blocks](../../reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R2.lean#L412) the first open condition asks for such palettes with a separate color for each block. For [fourteen or more](../../reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R2.lean#L431), the second permits disjoint blocks to share a color. Both conditions require existence of a suitable relabeling. They are sufficient conditions and may be stronger than the original coloring conclusion. A counterexample to one of the conditions would need a separate check for unrestricted colorability.

## Reproducing the finite checks

In this directory use Python 3.12 with assertions enabled.

```sh
python check39.py
```

The [verifier](check39.py) reads the stored witnesses and checks intersection constraints and the complete coloring, including all uncovered pairs. Regenerate from scratch with the following commands.

```sh
python templates39.py
python palette_sample.py
python singleton39.py
python check39.py
```

The [template data](templates39.json) give the 54 profiles, each with three point sets and three reflection sums. The [sample search](palette_sample.json) found valid labelings on 27 systems, including the order-three projective plane, a Fano plane completed with pairs, and a cyclic Steiner triple system on thirteen points. All 25 samples having at most thirteen large blocks also passed the [distinct representative test](singleton39.json). These examples test the method and do not verify the two hypotheses for arbitrary families.
