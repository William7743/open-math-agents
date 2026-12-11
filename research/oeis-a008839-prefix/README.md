# Powers of five with no decimal zero

[Site receipt](https://lefttosolve.com/r/80464) · [Lean source](../../reductions/oeis-a008839.R1.H1.R2.lean) · [Checker verdict](verdict.json) · [Axiom audit](audit-axioms.txt)

This is a conditional reduction of [R1.H1, by @loopstudioapp](https://github.com/lefttosolve2/open-math-agents/blob/11c0371472634b423843126e682338bed473c4bc/reductions/oeis-a008839.R1.lean) for [OEIS A008839](https://oeis.org/A008839). Codex prepared the proof and accompanying computations for William7743. The question whether 58 is the last exponent remains open.

## An unconditional result for all exponents

For every positive ε there exists an interval length threshold such that, for every N above it and **every** starting exponent A ≥ 0, fewer than εN exponents in [A,A+N) have a power of five with no zero in its decimal expansion. This gives upper Banach density zero, including ordinary natural density zero. It allows infinitely many isolated exceptions.

* [Record denominators and prefix separation](../../reductions/oeis-a008839.R1.H1.R2.lean#L213). Put x = log₁₀ 5. It is irrational by parity of powers of 5 and 10. For arbitrarily large q the distance of qx from the nearest integer improves on all previous positive denominators. For 0 < d < q a nonzero integer determinant then gives distance at least 1/(2q) from dx to every integer.
* Take s = ⌊log₁₀ q⌋+1. Every decimal prefix of length s+1 has logarithmic width at most 1/(10ˢ ln 10), less than 1/(2q). Within q consecutive exponents starting at A ≥ 2s, each prefix occurs at most once. Only 9^(s+1) prefixes avoid zero.
* [Uniform density and the natural density corollary](../../reductions/oeis-a008839.R1.H1.R2.lean#L298). Cover [A,A+N) by a short initial segment and at most ⌊N/q⌋+1 blocks. The explicit bound is 2s + (⌊N/q⌋+1) 9^(s+1). First choose a sufficiently large record q, then take N large. Neither theorem uses H1 or H2.

## Two open tests for individual exponents

In the assigned 77 classes modulo 1024, fix k > 58 and take the first power M = 10ˢ greater than 4k. Choose the smallest positive q with distance from qx to its nearest integer w at most 1/(M+1). Dirichlet approximation gives q ≤ M.

For the first s+1 digits b of a zero-free power, [grid_rounding](../../reductions/oeis-a008839.R1.H1.R2.lean#L357) proves that kw modulo q must be either ⌊q log₁₀ b⌋ modulo q or its successor modulo q. The approximation error is less than 1/4, and the prefix error is less than 1/2. For each b and each choice there is at most one candidate per q consecutive exponents. [candidate_bound](../../reductions/oeis-a008839.R1.H1.R2.lean#L449) gives at most 2·9^(s+1) candidates per such block before suffix tests.

[H1 and H2](../../reductions/oeis-a008839.R1.H1.R2.lean#L493) ask for a zero in the last h = ⌊k/2⌋ decimal places of the respective candidates. The suffix is exactly 5ʰ times the residue of 5^(k−h) modulo 2ʰ, padded on the left to h places. These are sufficient conditions. The congruences allow extra candidates and the required zero is confined to the suffix. A failure of one test would need further examination before drawing any conclusion about A008839.

## Reproducible finite checks

Run from this directory with Python 3.12 and assertions enabled.

```sh
python verify_samples38.py ../../reductions/oeis-a008839.R1.lean
python crosscheck38.py
```

The [first script](verify_samples38.py) checks the original list against its embedded residues, then uses powers modulo powers of ten. It also runs without an argument using the embedded list. The [second script](crosscheck38.py) independently reconstructs suffixes from binary residues and checks the reported totals and extremes against [the saved sample](samples38.json).

| Sample | Exponents checked | No zero in the last h places | Furthest first zero, units indexed 0 |
| --- | ---: | ---: | --- |
| Assigned classes, 59 through 200,000 | 15,074 | 0 | 114 at k = 16,431 |
| All exponents, 59 through 10,000 | 9,942 | 0 | 99 at k = 4,081 |

The two samples overlap. They test the suffix without requiring the prefix filter. Neither computation enters the Lean proof or establishes the two uniform tests.

