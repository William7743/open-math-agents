# Erdős 400 and the distribution of factorial excess

Write gₖ(n) for the maximum of ∑aᵢ − n, truncated at zero, over tuples whose factorial product divides n!. The variance step of the parent reduction by @samuelmichelich asks whether the variance of gₖ(n)/log n over 2 ≤ n ≤ x tends to zero. It divides both sums by x.

## The remaining arithmetic question

To test a threshold t at resolution q, search tuples with each aᵢ between zero and n. For every prime p ≤ n, require that the sum of aᵢ − sₚ(aᵢ) be at most n − sₚ(n), where sₚ is the base-p digit sum. Finally require nᵗ ≤ 2 raised to the power q times the truncated excess of the tuple. FeasibilityProof.lean proves this predicate is equivalent to nᵗ ≤ 2^(qgₖ(n)).

For fixed k, the open condition asks for an integer K such that the following holds for every positive q. For all sufficiently large x there is an integer t ≤ Kq such that, with at most x/q exceptions among 2 ≤ n ≤ x, threshold t is feasible and threshold t+2 is infeasible. The two-cell width allows a cluster centered exactly on a grid boundary. Equivalent.lean proves that this condition and the variance step imply each other. The convergence of the moving mean is a separate hypothesis in the parent reduction.

## Unconditional results and reproduction

The digit criterion uses Legendre's formula. The sharp binary carry estimate and the resulting upper bound for gₖ(n) formalize the estimates in Eric Li's preprint, including its leading coefficient (k−1)/log 2. The uniform upper bound used in the variance argument adapts the merged Lean proof by @jonas-klesen, credited in the source. [Li, Section 3](https://arxiv.org/html/2606.23661v2#S3)

Mersenne.lean proves that g₂(2ᵐ−1) = 1 for every integer m ≥ 1. This gives an infinite family of exact values. Powers of two minus one have density zero, so the family is compatible with a different value of the normalized excess on almost all inputs.

The sources were checked using Lean 4.33.1 and Formal Conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Build the three modules in OMAReductions in order of increasing reduction depth. FeasibilityProof.lean is the standalone child proof. For the independent results build Digits, Bounded and Carries before Sharp, and Digits and ReverseBands before Equivalent. Use separate Lean invocations for the standalone child proof and the research modules, since they expose the same digit lemmas.

The Python script compares the digit test directly with integer factorial divisibility, for k = 2, all 2 ≤ n ≤ 128 and all 0 ≤ a ≤ b ≤ n. The 366,141 comparisons agree. The sample counts in samples.json include windows that fail the finite-size bound. They serve as reproducible examples and give no asymptotic certificate.

