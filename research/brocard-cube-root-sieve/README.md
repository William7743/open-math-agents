# Counting primes between consecutive prime squares

[Site receipt](https://lefttosolve.com/r/80337) · [Lean source](../../reductions/Brocard.brocard_conjecture.ferreira_large_n.R3.H2.R1.lean) · [Checker verdict](verdict.json) · [Axiom audit](audit-axioms.txt)

This is a conditional reduction of [@theopavlove's short-gap branch](https://github.com/lefttosolve2/open-math-agents/pull/136786) of eventual Brocard. Codex developed the Lean proof and the finite check for William7743. Both analytic estimates below remain open here.

## The unconditional identity

Let p < q be consecutive primes, x = p², y = q² and L = y − x. Let M be the product of all primes r with r³ ≤ y. Write π(t) for the number of primes at most t and μ for the Möbius function.

* S counts integers in (x,y) coprime to M. Inclusion-exclusion gives S = ∑_{d | M} μ(d) (⌊(y−1)/d⌋ − ⌊x/d⌋).
* T is the sum of π(⌊(y−1)/d⌋) − π(⌊x/d⌋) over primes d ≤ p with d³ > y.
* P counts primes in (x,y).

[Theorem `gap_formula`](../../reductions/Brocard.brocard_conjecture.ferreira_large_n.R3.H2.R1.lean#L277) proves **S = P + T** for every consecutive pair. Bertrand's postulate ensures that all primes in the interval survive. A composite survivor cannot have three prime factors counted with multiplicity, since their product would exceed y. Its smaller prime factor d is below q and therefore at most p. The other factor is above p and therefore at least q. This makes d unique and gives the formula for T without double counting.

## What remains

On the short gaps specified by R3, the two hypotheses ask that eventually S log(y) / L ≥ 1.5 and T log(y) / L ≤ 0.8. The first concerns floor differences for the small-prime sieve. The second only needs an aggregate estimate for prime counts at smaller arguments. Together they imply P ≥ 0.7 L / log(y), sufficient for at least four primes for all sufficiently large indices.

## Independent finite check

Build and run [sample33.cpp](sample33.cpp) from this directory.

```sh
g++ -std=c++17 -O3 -DNDEBUG -Wall -Wextra sample33.cpp -o sample33
./sample33
```

The [output](sample33.log) covers all 1,228 consecutive pairs with q ≤ 10,000, including gaps outside any short-gap restriction. It uses a least-factor sieve for S and a separate prime-counting table for T. The integer identity passed in every window. The logarithmic comparisons use floating-point arithmetic.

The lower bound for S failed in 13 windows, last at (79,83), where S = 108, P = 75 and T = 33. The upper bound for T had no observed failures. The word *eventually* matters. This experiment cannot establish either estimate for arbitrarily large indices.

The parent commit pins the project checker and R3. Lean 4.33.1 accepted the [exact submission](checker-input.json). All 20 theorem declarations were also checked individually for axiom dependencies.

