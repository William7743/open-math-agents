# A two-stage collision criterion for decimal normality of π

The submitted Lean reduction proves both implications between the nonempty-word discrepancy step and two collision estimates. Both estimates for π remain open. [Submission receipt](https://lefttosolve.com/r/80094) · [Lean source](../../reductions/NormalNumber.pi_normal_base_ten.R1.H2.R1.lean) · [Parent step](https://lefttosolve.com/p/NormalNumber.pi_normal_base_ten.R1.H2)

## What to count

Fix integers k ≥ 1 and s ≥ 2. Put L = k s⁴. At each starting position from 0 through n − 1, take the next L digits after the decimal point, allowing overlapping windows. Count ordered pairs of positions, including equal positions.

- B counts pairs with the same pattern of digit halves. Each digit from 0 through 4 gives a zero, and each from 5 through 9 gives a one.
- E counts pairs with equal decimal words.

The two open bounds are 2ᴸ B ≤ s n² and 5ᴸ E ≤ s B, each for all sufficiently large n at fixed k and s. Together they allow the full collision count to exceed the uniform benchmark by a factor of s². At the first scale k = 1 and s = 2, the diagonal alone forces n ≥ 10¹⁶ / 4 for the combined estimate to hold at positive n.

## Why approximate collision bounds suffice

Split each long word into t = s⁴ consecutive k-digit words. For a fixed short word w, let q = 10ᵏ and score a long word by q times the number of those pieces equal to w, minus t. Under uniform counting the mean square of the score is t(q − 1). Cauchy–Schwarz bounds the square of the observed sum of scores by E times the sum of squared scores over the full alphabet.

Each offset changes the count of w by at most the shift in the window of starting positions. Summing the resulting endpoint errors costs at most q k t². For each fixed scale this error divided by n tends to zero. The remaining frequency error decreases as 1/s, so the short-word frequencies converge to the uniform values. Conversely, uniform long-word frequencies give both estimates because every projected word has exactly 5ᴸ preimages.

## Checks

Lean 4.33.1 verified both implications and the finite examples. All 18 public theorems were audited for axioms. The official checker also reports a module documentation warning in its staged file. [Checker verdict](verdict.json) · [Axiom audit](audit-axioms.txt)

For the first 20 fractional digits, the single-digit counts are E = 48 and B = 202. For the five length-16 windows in that prefix both counts equal 5. The sample checks indexing and projection. The independent Python calculation uses rational bounds from Machin's formula and verifies the second-moment identity on 90 small finite spaces. [Example code](examples30.py) · [Output](examples30.json)

