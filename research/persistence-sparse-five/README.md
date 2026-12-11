# Multiplicative persistence of sparse multiples of five

[Reduction receipt](https://lefttosolve.com/r/81058) · [Lean source](../../reductions/Arxiv.2110.04263.multiplicative_persistence_conjecture.R1.H2.R1.H2.R2.lean) · [axiom audit](audit-axioms.txt) · [project verdict](verdict.json)

Write D for the product of the decimal digits, with D(0) = 0. This contribution addresses [the trailing-five step](https://lefttosolve.com/p/Arxiv.2110.04263.multiplicative_persistence_conjecture.R1.H2.R1.H2) of @Oceanswave's reduction.

## A sharp five-step bound

**Every multiple of five with at most 33 digits different from 1 reaches a single digit in at most five iterations.** This allows arbitrarily many ones anywhere in the decimal string. The [separately checked witness](Sharp.lean) attains the bound.

```text
33575 → 1575 → 175 → 35 → 15 → 5
```

Multiples of five stay multiples of five. If a digit product is even, it ends in zero and the next step gives zero. Otherwise each non-unit digit lies in {3,5,7,9}. Give 3 weight one and 5 and 7 weight two. The odd first product is then 3^b · 5^(c+1) · 7^d, where b + 2(c+d) ≤ 64. This gives 12,529 exponent triples. Lean checks the four remaining steps on this finite set after screening the ten lowest positions for even digits. An even digit eliminates a case analytically.

## Suffix restrictions

Two integers whose decimal digits are all odd and which each have at least k digits agree modulo 10^k whenever they agree modulo 5^k. Each class modulo five has just one odd decimal digit. After fixing the units digit, subtract it, divide by ten and cancel a factor of two modulo the remaining power of five. The length condition prevents silent padding by zero.

In particular, a sufficiently long all-odd multiple of 5^32 ends in **71735999337397515773773193359375**. After division by 5^32, its quotient is 3081037711 modulo 2^32. The Lean proof computes the order of 5 modulo 2^32 as 2^30. For fixed odd cofactor, two exponents of five at least 32 giving dense all-odd words must therefore differ by a multiple of 2^30.

## What remains open

Call a state dense if more than 33 digits differ from one. H2 rules out two consecutive dense all-odd words starting from 3^b · 5^e · 7^d with e ≥ 1, using the suffix restrictions to prune candidates. This is a stronger sufficient condition. The paper on [odd terminal digits](https://arxiv.org/abs/2110.04263) does not exclude a later transition to zero.

[Run the finite sieve](scan59.py) with Python 3. It covers 0 ≤ b,d < 1024 and 1 ≤ e ≤ 1024, a box of 1,073,741,824 triples. Short values are checked separately. For longer values, the sieve uses the suffix truncated to min(e,32) digits and a lookup table for e ≥ 32. It leaves 2,094,575 large candidates for direct testing. The implementation cross-checks the entire 48³ box by brute force.

The [results](scan59.json) list 21 all-odd integers including 5, of which the largest is 13,559,717,115. Twelve give another all-odd word after one step, including the fixed point 5. No dense pair was found. The large Python search is separate from the Lean proof and cannot establish H2 for unbounded exponents.

Checked with Lean 4.33.1. The [input hashes](checker-input.json) identify the exact submitted reduction. The [witness audit](sharp-audit.txt) applies to Sharp.lean. Developed with Codex for William7743.

