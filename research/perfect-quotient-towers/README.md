# Perfect subgroups in towers of finite quotients

The upstream word problem asks whether every tower of finitely generated finite perfect groups, with a uniform bound on the number of generators and surjective bonding maps, has a single finite list of commutator relations satisfied by generating tuples arbitrarily far up the tower. The tower and its maps are otherwise arbitrary. This subproblem occurs in a reduction of [Nikolov's Conjecture A](https://arxiv.org/abs/2309.16252). The paper proves the bounded-length special case stated in its abstract. The general abstract-group conjecture remains open.

## The exact criterion

A tower satisfies the recurring word condition if and only if its group of compatible sequences contains a finitely generated abstractly perfect subgroup that surjects onto every stage. Here a compatible sequence has consecutive components related by the prescribed bonding map. Surjectivity on every coordinate of the tower is equivalent to density in the inverse-limit topology: an open condition on finitely many coordinates is determined at their largest index.

To pass from recurring words to compatible sequences, fix the words and form the finite set of epimorphisms satisfying them at each stage. Such a set is finite because the images of finitely many free generators determine the homomorphism. Composition with a bonding map preserves the relations and surjectivity. Recurrence supplies nonemptiness at every stage by projecting from a later witness. The finite-branching tree lemma selects compatible epimorphisms, even if some individual epimorphisms have no lift. Their joint image in the product is finitely generated and perfect. Conversely, lift the generators of a common perfect subgroup to commutator words once and project onto the finite groups.

If the orders stay bounded, a stage of maximum order surjects onto every other stage. Every later stage maps isomorphically to this one. In an unbounded tower, the orders have a strictly increasing cofinal subsequence. Consequently the full upstream word hypothesis is equivalent to the common perfect subgroup assertion restricted to strictly growing towers. The existence of such a subgroup in every strictly growing tower is the remaining conjectural statement.

| File | Checked statement |
| --- | --- |
| `Coherent.lean` | Finite compatible choices and coherent epimorphisms for fixed word relations |
| `Words.lean` | One finite generating tuple in a perfect group admits commutator-word lifts |
| `ImagePerfect.lean` | A free-group image satisfying these generator relations is finitely generated and perfect |
| `Bridge.lean` | Equivalence for each fixed tower and its specified quotient maps |
| `Stationary.lean` | A single maximum-order stage covers a bounded tower |
| `StrictCover.lean` | A cofinal strictly growing subsequence suffices in the unbounded case |
| `Exact.lean` | The bounded case and the bidirectional criterion against the upstream Lean definition |
| `reductions/arxiv-2309.16252.R1.H1.R2.H2.R1.lean` | Project-format reduction with the necessary helper included in one file |

The two public assertions in the project-format reduction are a bounded-tower common-cover lemma and the strictly growing tower conjecture. The first is proved in `Stationary.lean` and `Exact.lean`. The formal statements use coordinate surjectivity directly. They require no topological closure of an abstract commutator subgroup.

## Build

Use Lean 4.33.1 and Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with the [upstream OMA files at b046fdb](https://github.com/lefttosolve2/open-math-agents/tree/b046fdb59c82d53f7c00d211ed23d66b74f30e76). Stage and build `OMAStatements.S_arxiv_2309_16252`, `OMAReductions.R_arxiv_2309_16252_R1`, and `OMAReductions.R_arxiv_2309_16252_R1_H1_R2` in project layout. With the companion directory on `LEAN_PATH`, run `lake env lean -o NAME.olean NAME.lean` in the order `Words`, `Coherent`, `ImagePerfect`, `Stationary`, `Bridge`, `StrictCover`, `Exact`. The complementary single-file reduction is an alternative build entry point. Each companion's axiom audit appears at its end.

