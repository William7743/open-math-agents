# A242425. Prime powers among inverse squares

[Signed reduction](https://lefttosolve.com/r/80916) · [Lean source](../../reductions/oeis-a242425.R1.H2.R1.lean) · [OEIS A242425](https://oeis.org/A242425) · [Sun's MathOverflow question](https://mathoverflow.net/questions/332255)

The [parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/119363) by @gblacher2 isolates primes above 400. This file verifies the interval through 1373, proves an upper bound on the contribution from composite inverse residues at every prime, and gives a sufficient lower bound on the total weighted sum. The lower bound H2 remains open.

## Why the error has cube-root order

Write N = p − 1. Let V consist of the integers n strictly between 1 and N such that k²n ≡ 1 modulo p for some positive k with k² < p. We weight each distinct n by the von Mangoldt function Λ, which is log q at powers of a prime q and zero elsewhere.

Suppose n = d² is in V. Then (kd)² ≡ 1 modulo p, so kd must be congruent to 1 or −1. Yet 1 < kd and 2kd ≤ k² + d² < 2(p − 1), a contradiction. The strict upper endpoint matters. For p = 65537, the inverse of 256² is 65536, itself a square.

The total von Mangoldt weight of nonprimes through N is ψ(N) − θ(N). The squares alone contribute ψ(√N), since Λ(d²) = Λ(d). As none of them can be in V, subtracting that entire term and applying Mathlib's Chebyshev inequality gives

    ∑ (n in V, n composite) Λ(n) ≤ ψ(N^(1/3)) + ψ(N^(1/5)).

The lemma `nonprime_estimate` proves this bound for every subset of V. The lemma `cube_root_bound` gives an explicit bound of order N^(1/3). The lemma `prime_count_lower` bounds the excess of the total weight over the right side by the number of prime residues times log N.

## Why the cutoff is 1373

H2 asks for the total weight to exceed that upper bound at every prime above 1373. The inequality is stronger than merely having a prime inverse. It fails at 509, 613 and 1373, although all three have prime inverses. For example, 18² · 11 ≡ 1 modulo 509.

The Lean theorem `initial_interval` includes a table of certificates for all 487 odd integers from 401 through 1373. The kernel checks either a proper divisor or a pair (k,q), including primality of q. These checks do not rely on the numerical experiment.

## Reproduction and scope

The [standalone Python check](check_weights51.py) uses integer products to compare exponentials of the two weights exactly. Among 9,514 primes in (400, 100000], it finds 201,878 prime hits, 1,140 composite prime-power hits in the interior, and just the three exceptions to the proposed inequality listed above. The [results](check_weights51.json) give all exceptions, near-threshold values, and the excluded prime-power endpoint. This finite test gives no guarantee for primes above 100000.

The [project checker verdict](verdict.json), [input hashes](checker-input.json), and [axiom audit](audit-axioms.txt) identify the verified file and all 14 theorems.

