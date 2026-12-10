# Five prime quadruplets for the next 25,000 even indices of A236511

For positive integers x and y with x+y=n, put s=3φ(x)+φ(y). A witness is a split for which s−1, s+1, s+5 and s+7 are prime. The published OEIS entry records verification through n=50,000. This archive concerns every even n from 50,002 through 100,000, inclusive, and a finite-set formulation of the infinite even tail. [OEIS A236511](https://oeis.org/A236511)

## Finite results

All 25,000 inputs admit witnesses using just the five values s = 34,842, 55,332, 67,212, 69,492 and 79,692. [Certificate20_generate.py](Certificate20_generate.py) generates fresh witnesses from a totient sieve. The Lean theorem `Certificate20.even_split_five` checks the exact totients, the equality, primality of all four numbers and membership in the five-value list. The checker for primality and factorizations adapts [@advancedsuperintelligence's earlier finite proof](https://github.com/lefttosolve2/open-math-agents/pull/37729).

Two exact Python calculations also determine the tradeoff between the number of allowed quadruplets and their largest starting prime. The start is s−1.

| Choice over all 25,000 even inputs | Result |
| --- | --- |
| Fewest distinct quadruplets | 4 |
| Smallest possible largest start with exactly four quadruplets | 88,811 |
| Four values of s attaining it | 55,332, 67,212, 79,692, 88,812 |
| Smallest possible largest start with any number of quadruplets | 79,691 |
| Fewest distinct quadruplets at that cap | 5 |

At n=95,448, direct enumeration of all positive splits shows the smallest possible start is 79,691. To rule out every set of at most three quadruplets, the independent verifier uses 42 input values. It computes the complete set of feasible centers for each of those inputs, then checks that no three centers meet all 42 sets. [Independent verifier](VerifyCover.py) · [Obstruction rows](VerifyCover.json)

The five-center positive result has a Lean kernel proof. The optimization results in the table have independent exact Python checks. Run `python cover_scan.py` for the initial bit-set search and `python VerifyCover.py` for the cross-check using trial division and finite search.

## Infinite tail

For a positive totient value d, each prime divisor p of an inverse image x satisfies p−1 ∣ d. The totient product identity then gives x ∣ E(d), where E(d) is d times the product of all primes p ≤ d+1 satisfying that divisibility. Filtering the divisors of E(d) by φ(x)=d gives the entire positive inverse image of d. [Envelope.lean](Envelope.lean)

For a center s=30t+12, choose d=φ(x). The other totient must equal s−3d, which is divisible by 3. The positive integers y with 3 ∣ φ(y) are exactly those divisible by 9 or having a prime divisor congruent to 1 modulo 3. Pairing the two finite inverse images constructs all possible totals x+y for that center. [ThreeTotient.lean](ThreeTotient.lean) · [Fibers.lean](Fibers.lean)

The [upstream reduction](reductions/OeisA236511.conjecture.R1.H2.R1.H2.R1.lean) separates the five-center finite band from the assertion that these sets cover every even n>100,000. Only centers s≤3n need be considered for an input n. [Equivalent.lean](Equivalent.lean) proves that after the finite certificate, the covering assertion is equivalent to the assigned problem. Universal coverage remains open.

Universal coverage would require arbitrarily large prime quadruplets. Each individual split also satisfies n² ≤ 16 (2 ⌊log₂ n⌋ + 1) s². [Consequences.lean](Consequences.lean) proves both statements using the totient estimate in [PhiGap.lean](PhiGap.lean).

## Reproduction

Use Lean 4.33.1, [Formal Conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) and the [upstream parent reductions at bf7184f](https://github.com/lefttosolve2/open-math-agents/tree/bf7184fe7f32f5e73fbbde05239004f5e290b44c). Stage the two parent modules using the upstream checker. Put this directory and the staged modules on the Lean search path.

Run `python Certificate20_generate.py`, followed by `python Certificate20_split.py`. The latter prints the certificate module names in dependency order. Compile them one process at a time with `lake env lean -j1 -o NAME.olean NAME.lean`. The final audit prints the axiom dependencies. Compile Bridge, ThreeTotient, Envelope, Fibers, Criterion and Equivalent in that order to reproduce the reduction and equivalence.

The finite proof was checked in modules to limit peak memory. The standalone H1 submission bundled under `waiting/proofs` is prepared for the upstream checker once the parent reduction lands. Its final declaration was separately linked against the exact production H1 type using the modular certificate.

