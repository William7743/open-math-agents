# A014945: which primes can witness a nonsquarefree quotient?

Thomas Ordowski conjectured that whenever k > 0 divides 4^k − 1, the quotient (4^k − 1)/k is squarefree. The statement is credited to @Nealanio, and @timehub-uk's merged reduction shows that an offending prime would have to be a base-two Wieferich prime. This contribution characterizes which primes could occur in a counterexample. The general conjecture remains open. [OEIS entry](https://oeis.org/A014945) · [Parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/da387c5b9458134def1b3c5a9e160c8bfbc83a9f/reductions/oeis-a014945.R1.lean) · [Submission receipt](https://lefttosolve.com/r/80026)

## A finite test for a specified prime

Call an exponent k admissible if k > 0 and k divides 4^k − 1. Starting with a positive integer n, take the multiplicative order of 4 modulo the current odd entry, stopping at 1 or the first even entry. An admissible multiple of n exists exactly when the chain reaches 1. While an odd entry is greater than 1 its successor is strictly less than half its size. The first floor(log₂ n) + 1 entries suffice, and the lcm of these entries gives the least admissible multiple when the test succeeds. For example 19 goes to 9, then 3, then 1, so its least admissible multiple is 171.

For any prime p dividing 4^k − 1 at an admissible exponent k, the exponent of p in (4^k − 1)/k equals its exponent in 2^(p−1) − 1. Consequently the original conjecture is equivalent to the assertion that every base-two Wieferich prime reaches an even entry. The two familiar candidates fail the test: 1093 goes to 182, while 3511 goes to 1755 and then to 18. For any hypothetical Wieferich prime passing the test, the lcm construction gives its least admissible multiple and a counterexample there.

The parent distinguishes p dividing the exponent from p outside the exponent. The two branches imply each other. A failure would give arbitrarily large counterexamples in both branches for the same p.

## Cyclotomic values

For every positive n the normalized quotient (4^n − 1)/gcd(n,4^n − 1) is exactly the lcm of |Φ_d(2)| over divisors d of 2n. The normalized sequence is strongly divisible: the gcd of its values at m and n is its value at gcd(m,n). For an odd prime p, p² divides |Φ_d(2)| precisely when the order of 2 modulo p equals d and p² divides 2^(p−1) − 1.

The submitted obligations ask for squarefreeness of Φ_n(2) and Φ_(2n)(2) for every n passing the finite order-chain test. Together these obligations are necessary and sufficient. Both types of index have infinitely many distinct possible supporting primes, as witnessed by orders 3^a and 2·3^a for a ≥ 2. This support result asserts no Wieferich condition on the constructed primes.

## Further checked consequences

The original conjecture is equivalent to the squarefree-quotient clause in A069051 and implies the squarefree-quotient clause in A006521. The other clauses in those two entries are separate. Lean also proves the original assertion for every 1 ≤ k ≤ 146. Exactly seven exponents satisfy its divisibility condition in that interval: 1, 3, 9, 21, 27, 63 and 81. This finite proof includes primality certificates and exact quotient factorizations. [A069051](https://oeis.org/A069051) · [A006521](https://oeis.org/A006521)

## Verification

The project's pinned checker accepted the submitted reduction under Lean 4.33.1. The separate axiom audit covers 21 declarations, including the global equivalences, lcm identity, finite certificate and both directions of the reduction. An independent Python example checks the order-chain witness against direct enumeration through 3000 and the cyclotomic lcm identity through 200. [Proof source](../../reductions/oeis-a014945.R1.H2.R1.lean) · [Axiom audit](audit-axioms.txt) · [Checker verdict](verdict.json)
