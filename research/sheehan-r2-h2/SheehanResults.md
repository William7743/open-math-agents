# Alternate Hamiltonian cycles in the R2.H2 residual case

[Sheehan R2.H2](https://lefttosolve.com/p/LovaszPlummerConjecture.sheehan_conjecture.R2.H2) asks for a second Hamiltonian cycle in a 4-regular simple graph with a specified Hamiltonian rim. The unused edges form a disconnected 2-factor. The hypotheses rule out a simultaneous one-step shift of two chords and impose a component condition on cuts of size at most four. The unrestricted step remains open.

## A uniform four-chord construction

For every even `N ≥ 10`, take the cyclically labeled polygon and add the edges from each even vertex to its translate by two and from each odd vertex to its translate by four, with labels modulo `N`. Each vertex has four neighbors. The usual rim and the order beginning `0,1,5,6,4,2,3,7`, followed by the remaining rim in order, give two Hamiltonian cycles. The replacement uses exactly the new edges `1–5, 6–4, 4–2, 3–7`.

`SheehanRegular.graph_neighbors` and `graph_degree` verify the neighbor formula and regularity. `SheehanFamily.two_cycles` constructs two walks and proves their undirected edge sets differ. `SheehanFour.second_of_four_chords` applies the same replacement to any cyclic order with those four edges.

**Why four chords are necessary in this family.** The following argument covers arbitrary even order. The included Lean minimum certificate covers the ten-vertex member. Every rim edge changes parity and every chord preserves it. An even-length closed walk therefore uses an even number of chords, a fact checked in `SheehanParity.even_chords_of_alternating_cut`. A Hamiltonian cycle using exactly two chords would have one chord inside each parity class. Summing degrees on either class gives `N`, and its `N−2` rim edges each contribute one. The two deleted rim edges would then have four distinct endpoints. Write them as `(i,i+1)` and `(j,j+1)`. Of the three ways to pair these four endpoints, one restores the deleted edges and one closes each remaining path separately. Thus the only new pairing giving a single cycle is `(i,j)` and `(i+1,j+1)`. Translation by one would have to carry a chord of difference ±2 to a chord of difference ±4. Those differences are distinct modulo every `N ≥ 10`. A cycle using zero chords has the entire original rim as its edge set.

These graphs also satisfy the structural hypotheses of the step. The two parity classes separate the chord factor. The same difference calculation excludes a shifted pair, and reversing the cyclic numbering leaves that condition unchanged. For the cut condition, a nontrivial cut meets the rim at least twice. Every chord component is a cycle, so each contributes an even number of crossing edges. If no component crosses, each shore contains a whole component. If the total cut has size at most four and a chord component crosses, exactly one such component crosses, in two edges. A shore containing no whole component would lie inside that single monochromatic component. Its two or more vertices would contribute at least four crossing rim edges in addition to the two crossing chords. This proves the required cut condition. The exact Lean specialization of these hypotheses is provided for `N = 10` in `SheehanTenInstance.lean`.

## Two finite obstructions and a three-cut construction

- On nine vertices, use green cycles `(0,2,6,8,3,5)` and `(1,4,7)`. All the exact H2 hypotheses hold, including for arbitrary rim numberings. A second cycle exists, but there is no set independent on the rim and dominating off the rim. A dominating set must meet the green triangle. Symmetry allows vertex 1, so rim independence excludes 0 and 2. Dominating those vertices forces 5 and 6, which are consecutive. The independent-domination sufficient condition is due to [Thomassen](https://www.sciencedirect.com/science/article/pii/S0095895697917949). See `SheehanInstance.lean`.
- On ten vertices, use green cycles `(0,2,4,6,8)` and `(1,5,9,3,7)`. The Lean certificate covers every Hamiltonian walk with a different undirected edge set and proves it uses at least four green edges. The walk `0,1,2,3,7,6,4,5,9,8,0` attains four. The finite search has a proved completeness lemma for arbitrary duplicate-free vertex orders. See `SheehanTen.lean` and `SheehanTenInstance.lean`.
- For a general rim, cut the cyclic order into three contiguous blocks `P,Q,R`. If the three new boundary edges in `Q,P,R` exist, that ordering gives a Hamiltonian cycle. One off-rim boundary edge certifies a different edge set. See `SheehanSwitch.second_of_three_cuts`. The connected spanning 2-factor criterion is in `SheehanFactor.lean`.

## Exhaustive labeled computations

Fix the rim as `0,1,…,n−1,0` and enumerate all edge-disjoint simple 2-factors. Filter by all three structural conditions, and search for a second Hamiltonian cycle in the resulting union. Counts are for a fixed labeled rim. Rotations and reflections can count separately.

| Vertices | Residual 2-factors before filters | After all filters | With second cycle |
| ---: | ---: | ---: | ---: |
| 5 | 1 | 0 | 0 |
| 6 | 4 | 0 | 0 |
| 7 | 30 | 0 | 0 |
| 8 | 248 | 0 | 0 |
| 9 | 2,316 | 12 | 12 |
| 10 | 23,687 | 307 | 307 |
| 11 | 263,652 | 4,763 | 4,763 |
| 12 | 3,178,529 | 67,855 | 67,855 |

The independent finite audit covers orders 5–10. Among the 319 survivors there, the directed three-cut replacement works on 282. Allowing arbitrary reconnection after three cuts covers 317. The remaining two are rotations of the ten-vertex example. The rows for orders 11 and 12 are exhaustive Python computations with one implementation. The general Lean lemmas and the two exact Lean instances are separate from these counts.

## Reproduction

Use Lean `v4.33.1` and [formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Put the [merged R2 source](https://github.com/lefttosolve2/open-math-agents/blob/1faf6bc3541ccdd5ec72c68cd46a12d533d802aa/reductions/LovaszPlummerConjecture.sheehan_conjecture.R2.lean) at `OMAReductions/R_LovaszPlummerConjecture_sheehan_conjecture_R2.lean` in that checkout, with its dependencies available. Copy the files in this directory to the checkout root and run the following commands.

```sh
lake build +OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R2
for m in SheehanFactor SheehanSwitch SheehanFour SheehanFamily SheehanRegular SheehanParity SheehanOrientation SheehanNine SheehanInstance SheehanTen SheehanTenInstance; do
  lake env lean -DwarningAsError=true -o ".lake/build/lib/lean/$m.olean" "$m.lean" || exit 1
done
```

The `#print axioms` checks for the headline theorems list only standard Lean axioms. The scans require Python 3.10 or newer and the standard library.

```sh
python3 SheehanScan.py --max-n 12 --seconds 1200
python3 SheehanCrosscheck.py
python3 SheehanThreeScan.py
```
