# A single residue class suffices for the density lower bound

[Signed reduction](https://lefttosolve.com/r/80689) · [Lean source](../../reductions/OeisA234642.conjecture.R2.H1.R1.H2.R1.H1.R1.lean) · [Parent step](../../reductions/OeisA234642.conjecture.R2.H1.R1.H2.R1.lean)

## Status and analytic inputs

This reduction proves the density estimate conditional on two published prime-counting inequalities. The Lean proof of each inequality remains open. The separate centered-correlation question and the original [A234642 conjecture](https://oeis.org/A234642) remain outside the conclusion.

The inputs are the two sides of [Bennett, Martin, O'Bryant and Rechnitzer, Corollary 1.6, p. 6](https://arxiv.org/pdf/1802.00085#page=6). Let Pᵣ be the number of primes up to x congruent to r modulo six. For r in {1,5}, put L = x/(2 log x). The paper gives

    L < Pᵣ < L (1 + 5/(2 log x)).

Indeed φ(6) = 2 and the paper requires x ≥ 50·6² = 1800. Both Lean hypotheses use only integer x ≥ 4000.

## Lean argument

For x = 2t ≥ 4000, log x ≥ 15/2. Thus each class count is at most 4/3 of the other. Write P = P₁ + P₅. Each class has at least 3P/7 primes.

The map n ↦ x−n is a bijection from the chosen class r in [0,x] to its reflected class s. The following choices ensure both are reduced classes.

| x mod 6 | r | s |
| --- | --- | --- |
| 0 | 1 | 5 |
| 2 | 1 | 1 |
| 4 | 5 | 5 |

For C integers in the chosen class, the corresponding term of the density sum is PᵣPₛ/C. Because 49C ≤ 9(x+1), that one term is at least P²/(x+1). All remaining terms are nonnegative. The argument does not require t to be composite.

## Checks

The [project verdict](verdict.json) and [axiom audit](audit-axioms.txt) refer to the [verified file](checker-input.json) on the parent commit's checker. With the repository's Lean environment set up, run `bash tools/check.sh reductions/OeisA234642.conjecture.R2.H1.R1.H2.R1.H1.R1.lean verdict.json`.

Run `python3 sanity42.py` here to reproduce the [independent sieve test](sanity42.json). It verifies the class ratio at 1,996,000 integer cutoffs from 4001 to 2,000,000 and the single-term inequality at all 998,000 even cutoffs in that interval. It checks the consequences using integer arithmetic. It does not verify the analytic estimates themselves.

