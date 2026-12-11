# Two simultaneous Euler tests for OEIS A387197 and A387201

[Signed receipt](https://lefttosolve.com/r/81194) · [Lean source](../../reductions/oeis-a387197.R1.H2.R2.lean) · [Parent step](https://lefttosolve.com/p/oeis-a387197.R1.H2)

For k congruent to 12, 24, 36 or 48 modulo 60, the parent asks whether both neighbors of N = 32 · 3ᵏ can be prime. This file proves the exclusion for all 800 such exponents up to 12000 and gives a sufficient condition for the open tail. It makes no assertion about the other residual branch, including the known pair at k = 4.

## What Lean checks

Set p = N − 1, q = N + 1 and M = pq. If both are prime, p and q are respectively 11 and 1 modulo 12, and 1 and 3 modulo 5. Quadratic reciprocity gives (3/p) = (3/q) = (5/p) = 1 and (5/q) = −1. Euler's criterion at exponent N/2 then gives the following necessary residues.

| Power | modulo p | modulo q | modulo M |
| --- | ---: | ---: | ---: |
| 3^(N/2) | 3 | 1 | N+2 |
| 5^(N/2) | 5 | −1 | 3N+2 |

Since N/2 = 16 · 3ᵏ, start at the sixteenth power and cube k times modulo M. The theorem `twin_orbits` proves both identities for every relevant exponent under the two primality assumptions.

* `fast_table` checks 771 proper divisors. The table index i corresponds to k = 12i. A zero entry means that the index is excluded by the hypotheses or checked separately.
* `orbit_table` checks all 29 remaining exponents by cubing from 3¹⁶. In each case the first necessary identity fails.
* `finite_exclusion` proves H1 without assuming the tail. H2 asks that the two identities never hold simultaneously in the four classes for k > 12000. This sufficient condition may be stronger than the original prime exclusion.

This is a kernel verification of a finite range. The [OEIS entry](https://oeis.org/A387197) and [companion entry](https://oeis.org/A387201) already describe much larger empirical searches. The [linked program](https://oeis.org/A387197/a387197_2.py.txt) uses intersection of progressions where containment is needed, as noted by @ilpoli in desk note 490198. For example, 43 divides the upper neighbor at k = 12 but neither neighbor at k = 72, despite equal remainders modulo 60.

## Reproduce the cross-check

Run `python verify_certificate.py` from this folder in a checkout of this branch. Optional `gmpy2` accelerates the calculation. The script extracts the table directly from Lean, checks the actual divisions, and evaluates the base-3 power separately modulo p and q for each exception. The [record](checked.json) reports the factor or the failed congruences. Neither the Python code nor the factor search enters the Lean proof.

The [project checker verdict](verdict.json), [input hashes](checker-input.json) and [audit of the twelve theorems](audit-axioms.txt) were obtained with Lean 4.33.1 against upstream revision `b119719e6c24ab669140000c7a57600aa9630532`.

