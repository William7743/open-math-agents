# A351832. Locally soluble sextics and a progression theorem

[Signed reduction](https://lefttosolve.com/r/80826) · [Lean source](../../reductions/oeis-a351832.R1.H2.R1.lean) · [OEIS](https://oeis.org/A351832) · [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/116358)

The step left by @Cameron-Lyons asks for a representation of every natural number n congruent to 3 modulo 8 as x⁶ + y⁶ − a² − b². The reduction proves H1 unconditionally. H2 is an open sufficient condition.

## What holds for every n congruent to 3 modulo 4

Fix a bound B. Set c = 6(B+1), k = cn, and choose a prime q dividing f = c⁶n⁵ − 1. Then q divides k⁶ − n = nf and is coprime to k, since k divides f+1. In particular q divides neither 6 nor 12.

If q² divides k⁶ − n, replace k by k + 2q. Modulo q² this changes the sixth power by 12qk⁵, which is nonzero modulo q². Otherwise keep k. The resulting even y gives D = y⁶ − n ≥ B with D ≡ 1 modulo 4 and q dividing D exactly once. Thus X⁶ + D is Eisenstein at q.

For any M > 0 take t to be the product of the distinct primes dividing 4M that do not divide D. This includes 2. A prime dividing 4M divides exactly one of t and D, so t⁶ + D is a unit modulo 4M. Dirichlet's theorem gives a prime in its residue class. That prime is 1 modulo 4, hence a sum of two squares a²+b². This proves the local claim in `normalization`.

Now keep y, a and b fixed. For all sufficiently large x congruent to t modulo M, the represented number x⁶ + y⁶ − a² − b² is positive and congruent to n modulo M. The theorem `represented_in_progression` gives arbitrarily large such numbers. It does not give a representation of n itself.

## What remains

For every sufficiently large D satisfying the hypotheses above, H2 asks for an even t for which t⁶ + D has at most one distinct prime divisor congruent to 3 modulo 4. Such a divisor must occur with even multiplicity because the value is 1 modulo 4. The lemma `one_bad_factor` removes two copies at a time. This gives an exact representation.

A prime value would suffice, as shown by `of_prime_values`. The existence of such a value is only a hypothesis. The reduction also permits composite values with arbitrarily many prime divisors congruent to 1 modulo 4.

## Verification

The [checker verdict](verdict.json), [input hashes](checker-input.json) and [axiom audit](audit-axioms.txt) cover the Lean file. The separate [finite check](sanity45.py) records [witnesses](sanity45.json) for all 2,500 inputs n ≡ 3 modulo 4 up to 10,000. It also tests 393 pairs (n,q) at B = 0 for n up to 500, including three instances requiring the shift by 2q. These examples do not establish H2.

