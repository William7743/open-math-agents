# Alon–Tarsi counts for the Left to Solve reduced-square statement

For a positive even order with neither neighbor prime, the numbers of reduced Latin squares of positive and negative row–column sign differ at every such order below 120 except for two cases left conditional by this Lean development. The nine unconditional orders are **26, 34, 50, 56, 64, 76, 86, 92 and 116**.

## Attribution and scope

The underlying Alon–Tarsi theorem for order 26 and the gap-three criterion are by Nils Juenemann. See [the preprint and its verification statement](https://hexagonmath.org/2611.01286v1) and [the author's Apache-2.0 Lean source](https://github.com/totallyunknown/latin-squares-lean/tree/57f595ada67e2de391d15ea9907c8fd84fba9fd3). The tag uses Lean 4.34.0. The compatibility script adapts lemma names, derivative parameters and proof steps for 4.33.1. The build reads source files with their original headers and license.

The contribution here identifies the paper’s signed sum on all Latin squares with the difference of the two cardinalities in the OMA definitions. The equivalence keeps the underlying table and transports its row and column permutations. OMA's existing normalization theorem then transfers nonvanishing to the reduced squares. The finite residue certificates and the equivalence with the remaining OMA problem are separate kernel-checked results. The original proofs of the modular criteria and the OMA normalization remain credited to their respective projects.

| Order | 26 | 34 | 50 | 56 | 64 | 76 | 86 | 92 | 116 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Prime three below the order | 23 | 31 | 47 | 53 | 61 | 73 | 83 | 89 | 113 |
| Four times the Kurepa sum modulo that prime | 20 | 10 | 35 | 19 | 46 | 21 | 65 | 48 | 29 |

Each listed residue differs from 5. The assumptions at orders 94 and 118 are the author's explicit full-layer congruences. The preprint gives computer-assisted results for them. Here `reduced_below_120` takes both as inputs. The theorem `h3_iff_residual` is unconditional. It leaves every order at least 94 with both neighbors nonprime and without a gap-three certificate to be settled. For example, every order of the form `120 + 2310*k` has composite neighbors and composite predecessors at gaps three and five.

## Files

- `SignedSum.lean` and `BridgeOfficial.lean` identify the signed sum and instantiate the bridge at order 26.
- `Latin26Prefix.lean` and `LatinOrderRange.lean` check the finite residues, completeness of the enumeration and the infinite progression.
- `LatinFrontier.lean` gives the unconditional and conditional results in OMA's exact types, the gap-five implication, and the residual equivalence.
- `Verification.txt` records the pinned replay. The OMA statement module contains the project's open conjecture. No result proved here depends on its placeholder, as the axiom audits show.

## Reproduce on Linux

Use Lean and Lake 4.33.1, Python 3 and Git. Check out [FormalConjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and install its pinned Mathlib build cache. Check out Juenemann's source at the commit linked above and [the OMA sources](https://github.com/lefttosolve2/open-math-agents/tree/a32726d7f97ded2c1798a20714457952adf65071) at `a32726d7f97ded2c1798a20714457952adf65071`. Pass a fresh path as the last argument.

```sh
bash replay.sh /path/to/formal-conjectures /path/to/latin-squares-lean /path/to/open-math-agents /tmp/latin-replay
```

The script checks source blob IDs and rebuilds the paper dependency closure and all three OMA modules in the fresh directory. The new Lean files compile with warnings treated as errors. The expected proof axioms are `propext`, `Classical.choice` and `Quot.sound`.
