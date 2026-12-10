# How much of Sun's signed harmonic grid follows from known estimates?

The [assigned reduction step](https://lefttosolve.com/p/OeisA212496.conjecture_6.R1.H2.R1.H2) concerns the rational partial sum

`b(n) = sum_{k=1}^n (-1)^(k+Omega(k)) / k`.

Here Omega counts prime factors with multiplicity. The sign agrees with Sun's exponent k−Omega(k). For j ≥ 250,000 and 0 ≤ i < 20,001, let q = 10,000j², a = q + ij and m = a+j. The step asks whether every such pair satisfies

`b(m) > -log(log(a))/sqrt(m) + j/a.`

## Finite portion covered by a published calculation

Mossinghoff and Trudgian's Theorem 1.2(d) gives the minimum of b(n)√n on the positive integers through 750,000,000,000,000, approximately −2.3108948. [FiniteWindow.lean](FiniteWindow.lean) takes the weaker bound −5/2 as an explicit hypothesis and proves the grid inequality throughout this range. [Paper, definition (1.7) and Theorem 1.2(d)](https://arxiv.org/pdf/2007.14537)

[Cutoff.lean](Cutoff.lean) identifies the exact set of parameters in the range. It includes rows 250,000 through 273,860 in full, followed by columns 0 through 5,574 in row 273,861. Thus the published computation covers 477,249,436 parameter pairs. The next pair in that row has m = 750,000,000,258,936. Run `python coverage19.py` to reproduce the count using integer arithmetic.

## What remains in the tail

- [Variation.lean](Variation.lean) bounds the change in b between any positive u ≤ v by (v−u)/u. [NegativeWindow.lean](NegativeWindow.lean) proves the target inequality if a nonnegative sample occurs between the row base and the endpoint, at most 100j before the endpoint.
- [RowBound.lean](RowBound.lean) shows that when log(log(q)) ≥ 300, a single nonnegative sample anywhere from q through q+20,001j certifies every endpoint in the row. The constant is sufficient for the proof and need not be optimal.
- [Dyadic.lean](Dyadic.lean) proves b(n) = −T(n) − T(⌊n/2⌋) for the usual reciprocal Liouville sum T(x) = ∑ λ(k)/k over 1 ≤ k ≤ x. The even terms contribute a rescaled copy of the original Liouville sum.
- [Criterion.lean](Criterion.lean) reduces the assigned statement to the published finite estimate and an upper bound on T(m)+T(⌊m/2⌋) on the remaining negative windows. [Equivalent.lean](Equivalent.lean) gives the reverse implication under the finite estimate. The universal tail bound is open here.

## Arbitrarily large complete rows

The same paper proves that b(n)√n is positive for infinitely many positive integers n. [GridArithmetic.lean](GridArithmetic.lean) finds a row containing an arbitrary sufficiently large sample. [Cofinal.lean](Cofinal.lean) uses the sign consequence of the paper as an explicit hypothesis and proves that for every lower cutoff J, some j ≥ J satisfies the grid inequality for all 20,001 values of i. This gives no bound on gaps between such rows. [Paper, Theorem 1.3, formula (1.14)](https://arxiv.org/pdf/2007.14537)

## Reproduction

The files use Lean 4.33.1, [Formal Conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) and [open-math-agents at 081c648](https://github.com/lefttosolve2/open-math-agents/tree/081c6481de884776bd149f3ff4b85fcaacae4605). Stage the original A212496 module and the two parent reductions with the project checker. With this archive and the staged modules on the Lean search path, compile Variation, Dyadic, FiniteWindow, GridArithmetic, Cutoff, NegativeWindow, RowBound, Cofinal, Criterion and Equivalent using `lake env lean -o <name>.olean <name>.lean`. The standalone [upstream submission](reductions/OeisA212496.conjecture_6.R1.H2.R1.H2.R1.lean) imports the original parent directly.

