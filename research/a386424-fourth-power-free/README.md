# Fourth-power-free terms of OEIS A386424

Antti Karttunen's first conjecture for [A386424](https://oeis.org/A386424) asks whether 1 is its only square and 2 is its only term of the form twice a square. An integer belongs to the sequence when it has the same powerful part as its divisor sum. The powerful part keeps each prime power in the factorization whose exponent is at least two, with that exponent unchanged. [Submitted reduction](https://lefttosolve.com/r/77330) · [Parent reduction by @Value-DD](https://github.com/lefttosolve2/open-math-agents/blob/5ccd253fc478047ee8c915215eca32190ec89a58/reductions/oeis-a386424.R1.lean)

**Both conclusions hold for every positive integer divisible by no prime fourth power.** The theorem `conjecture_on_fourth_power_free` in the submitted file has no conjectural inputs. It covers integers of arbitrary size. The general conjecture remains open. [Lean source](../../reductions/oeis-a386424.R1.H1.R1.lean)

## Why squarefree roots can be excluded

Write σ for the divisor sum. Equality of the powerful parts of a positive integer N and w² is equivalent to N = w²k with k squarefree and coprime to w. For an odd root w > 1 satisfying this equality with N = σ(w²), the multiplier k must be odd and at least three.

When w is squarefree, σ(w²) is the product of the terms q²+q+1 over primes q dividing w. Every prime divisor of such a term equals three or is one modulo three. Indeed, away from three a root of X²+X+1 has multiplicative order three. Since w² divides σ(w²), this restricts the primes in w. Every prime in w other than three now contributes a factor of three to σ(w²). Yet w²k has 3-adic valuation at most three because w and k are squarefree. This leaves at most four primes in w, contradicting the lower bounds below.

For a term 2w² with odd squarefree w, the corresponding equality is 3σ(w²) = w²k. If three does not divide w, cancellation reduces it to the square case. If three divides w, then the 3-adic valuation of σ(w²) is exactly one. This leaves at most one prime q other than three in w. The single-prime case is immediate. In the two-prime case q² would divide 39(q²+q+1); the second factor is one modulo q, and 39 is squarefree. The parent reduction's parity lemmas handle even roots.

## What remains in the odd square branch

| Multiplier k = σ(w²)/w² | Minimum number of distinct primes in w |
| --- | ---: |
| 3 | 33 |
| 5 | 179 |
| Odd k ≥ 7 | 1,173 |

The abundancy is strictly less than the product of p/(p−1) over the distinct primes in w. For a fixed number of factors, this product is largest at the smallest allowed primes. A prime multiplier cannot divide w. Excluding 3, the product first exceeds 3 at prime 149. Excluding 5, it first exceeds 5 at prime 1087. Excluding 7, it first exceeds 7 at prime 9479. For odd k > 7 the missing factor can be put back at a cost of at most 7/6; even seven times that factor is below nine. The Lean kernel certifies the strict upper bounds before each crossing. Run `python bounds_check.py` to independently check both sides of each crossing using exact fractions.

The reduction also proves valuation constraints. If p is an odd prime and p−1 is a power of two, only components based at q ≡ 1 (mod p) can contribute p to σ(w²). Such a component contributes exactly the p-adic valuation of 2v_q(w)+1. For multiplier p = 3 or 5 those contributions must sum to exactly one. The three open cases in the submitted file incorporate these restrictions. The reverse implication is proved by `necessary`.

## Verification

The fixed project checker ran with Lean 4.33.1. The [verdict](verdict.json) and [input checksum](checker-input.json) identify the exact file, and the [separate axiom audit](audit-axioms.txt) includes the unconditional fourth-power-free theorem and both directions of the reduction. To reproduce the project check in the pinned formal-conjectures environment, run `bash tools/check.sh reductions/oeis-a386424.R1.H1.R1.lean verdict.json` from the repository root.
