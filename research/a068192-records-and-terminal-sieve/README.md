# Prime records and the first composite term of A068192

Let F be four times the product of the preceding terms. The new term is the least integer d ≥ 2 for which F−d is prime. This is equivalent to subtracting the largest prime strictly below F−1. The sequence starts with 2. Indices in the Lean files start at 0. [OEIS A068192](https://oeis.org/A068192)

## The short-gap question

For n ≥ 1000, on the assumption that all earlier terms are prime, the upstream H3 asks for a prime p < F−1 with F−p < W, where W = (2⌊√⌊√(n³)⌋⌋+1)². The new [reduction](../../reductions/oeis-a068192.R1.H3.R1.lean) gives two independent arithmetic obligations. Both remain open.

1. On a certified prime prefix through n, check the bound only when the term at n exceeds every term at indices 1000 through n−1. At such a record, find a prime d < W with F−d also prime. The least-offset property transfers that bound to the actual term. Every other prime term inherits the bound from an earlier term because W is nondecreasing.
2. At a first composite term at index n ≥ 1000, form the offsets 2 ≤ d < W with gcd(F−d,W!) = 1. Rule out an assignment of distinct primes q to all these offsets with W < q, q² ≤ F−d and q dividing F−d. If there is no prime in the window, the least prime factors provide this assignment. Two offsets cannot have the same assigned prime because their positive difference would be smaller than q. There is at most one eligible composite index.

[Exact.lean](Exact.lean) proves the converse to the reduction and uniqueness of the terminal index. It also shows that a composite term below W has a prime factor at most 2⌊√⌊√(n³)⌋⌋ that is missing from the running product. [Sieve.lean](Sieve.lean) gives the interval certificate for general F and W. The construction adapts the previous-prime bounds from @perturbedmuffin's parent reduction and uses @Dugongue's upstream sequence definition.

## Two unconditional consequences

Every term is at least 2 and is coprime to the product of all preceding terms. This also gives pairwise coprimality. [Coprime.lean](Coprime.lean)

Carl R. White proposed choosing the least prime summand in a Goldbach representation of F. The two constructions agree at every step exactly when the original sequence has only prime terms. For any alternative sequence satisfying the Goldbach recurrence, a common prefix forces the next original term to be at most the next alternative term, with equality exactly when the original term is prime. [Goldbach.lean](Goldbach.lean)

## Checked finite data

Lean verifies primality of the first 28 terms of the actual recurrence. Candidate values come from Mauro Fiorentini's OEIS table. The certificate checks the prime complementary summands, composite complements at smaller offsets, and the running products. The final term covered is 97. [Base verifier](PrefixBase.lean) · [First 24 terms](Prefix.lean) · [Terms 25–28](PrefixMore.lean)

For a separate computation, take the product of all 1000 published table entries and multiply by four. For that particular F all 7101 integers F−d, for 2 ≤ d ≤ 7102, are composite. The independently replayed certificate uses 6972 explicit proper divisors and 129 base-2 Fermat witnesses. At d=7103, GMP reports a probable prime, and W=126025. Proving primality there and identifying the full 1000-entry table with the Lean recurrence are still outstanding. [Replay script](audit_numeric_composites.py) · [Witnesses](audit_numeric_composites.json)

## Reproduction

Use Lean 4.33.1 and the repository revision from which this branch was created. Stage the upstream statement and parent reduction with the project checker. On a Lean search path containing those modules, compile Coprime, Goldbach, Reflect, Window, Sieve, Reduction and Exact. For the finite prefix, compile PrefixBase, Prefix and PrefixMore. The research modules and the standalone submission define the same two hypotheses and are compiled separately.

Download [Fiorentini's 1000-term table](https://oeis.org/A068192/b068192.txt) as `oeis-table.txt` next to the Python scripts. The replay script verifies its SHA-256 before checking the 7101 witnesses. Use Python 3.10+ with gmpy2 for the numerical audit and SymPy for the prefix generator.

```sh
python audit_numeric_composites.py
python audit_numeric.py
python prefix_generate.py --rows 24
python prefix_generate.py --rows 28 --after 24 --output PrefixMore.lean
```
