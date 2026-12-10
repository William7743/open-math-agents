# A finite local test for Schinzel's Hypothesis H

The [submitted Lean reduction](https://lefttosolve.com/r/77283) concerns the polynomial-family hypothesis introduced by @hafidh561 for [OEIS A158361](https://oeis.org/A158361). The original question asks for infinitely many primes p for which p⁴+16 is prime. The prior reduction applies Schinzel's Hypothesis H to two polynomials. [Pinned parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/545efe76c8d26cf15acf9b212b92a1c78198ac1f/reductions/oeis-a158361.R1.lean)

## What the reduction proves

Let D be the sum of the degrees of a finite family of nonconstant irreducible integer polynomials with positive leading coefficients. For any prime q > D, none of the polynomials becomes the zero polynomial modulo q. Their combined set of roots has at most D elements, so some input avoids them all. The remaining local tests involve only primes q ≤ D. The Chinese remainder theorem combines their witnesses in one residue class modulo D!, with representatives beyond any prescribed bound.

Translating the input by such a representative preserves degrees, leading coefficients, and irreducibility. In the translated family the constant coefficients already pass every test for primes q ≤ D. Finding just one simultaneous prime value for every such normalized family therefore gives prime values arbitrarily far out in every admissible family. The converse is checked in Lean as well.

Two open cases remain. The first concerns at least two linear polynomials. Dirichlet's theorem on arithmetic progressions handles a single linear polynomial, including a negative constant coefficient. The second concerns families containing a polynomial of degree at least two. The theorem `quartic_prime_pairs_of_nonlinear` shows that the second case alone implies the original OEIS conjecture. For the pair X and X⁴+16 the total degree is five, and input 1 yields values 1 and 17, simultaneously avoiding 2, 3, and 5.

## Two unconditional results for the quartic

- For each odd prime q, the number of residue classes excluded by X(X⁴+16) is five if q ≡ 1 (mod 8), and one otherwise. Modulo 2 there is one excluded class. For a nonzero root of the quartic, dividing by 2 gives an element of order eight. [Exact root counts](Quartic25.lean)
- For every bound B there are arbitrarily large prime inputs p for which p⁴+16 is composite and has no prime divisor ≤ B. To see how both conditions can hold, take M to be the product of 2i+1 for 0 ≤ i ≤ B and put a = M+2. The class of a is coprime to M(a⁴+16). Dirichlet supplies primes p > a in this class. Then a⁴+16 is a proper divisor of p⁴+16. Every odd prime q ≤ B divides M, so p⁴+16 is congruent to 32 modulo q. The quartic value is odd as well. [Composite values surviving every fixed sieve](QuarticSieve.lean)

## Reproduction

The checkout containing this directory has the submitted file in [reductions](../../reductions/oeis-a158361.R1.H1.R1.lean). Run the project's `bash tools/check.sh reductions/oeis-a158361.R1.H1.R1.lean verdict.json` at the checkout root with the project's pinned formal-conjectures environment. The submitted reduction, its converse, and both auxiliary quartic results were checked with Lean 4.33.1. The two auxiliary files import Mathlib and compile independently using `lake env lean` in the same pinned environment. The checker verdict, input checksum, and [axiom audit](audit-axioms.txt) accompany the source.
