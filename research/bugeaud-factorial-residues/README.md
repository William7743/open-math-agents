# Factorial approximations and short intervals for powers of e

The upstream problem asks whether the distance from e^n to the nearest integer fails to tend to zero. The parent reduction by @Cameron-Lyons introduces a lower bound involving the maximum distance over the dyadic interval [n, 2n].

The new reduction and proofs are credited to @William7743. Let q = n! and let p/q be the Taylor polynomial of degree n for exp evaluated at 1. FactorialApproximation.lean proves that the error in replacing e^k by (p/q)^k is at most exp(-n) for all k ≤ 2n once n is sufficiently large. The remaining hypothesis uses only natural numbers. Writing r(k) for the distance from p^k to the nearest multiple of q^k, it asks whether on every sufficiently late dyadic interval either some r(k)/q^k is at least a fixed positive threshold, or every r(k)/q^k is exponentially small.

ShortGap.lean proves an independent unconditional bound. For each positive integer L and all sufficiently large n, the interval [n, n + floor(n/L)] contains a nonzero two-by-two Hankel determinant of rounded powers and a rounding error at least c exp(-(n + floor(n/L))) for a fixed c > 0. This bound still allows the distances to tend to zero. The integer residue hypothesis and Bugeaud's original problem remain open.

The sources use Lean 4.33.1 and the Formal Conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The OMAReductions directory supplies the parent and child modules. Build Geometric, DenGrowth and DetBound before ShortGap. The theorem OMA.solution in FactorialApproximation.lean proves H1 of the child reduction.
