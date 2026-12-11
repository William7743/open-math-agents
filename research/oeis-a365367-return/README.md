# A365367. Exact finite-time returns for the rounded 5/3 map

[Signed reduction](https://lefttosolve.com/r/80773) · [Lean source](../../reductions/oeis-a365367.R1.H2.R2.lean) · [OEIS A365367](https://oeis.org/A365367)

## Unconditional results

Start at a positive integer n and repeat x ↦ (5/3) round(x). Call n a survivor at time k if none of the first k steps gives an integer larger than n.

**Exactly 2^k of any 3^k consecutive positive starts survive at time k.** The Lean theorem `exact_tail` allows an arbitrary starting point for the block. For example, every block of 81 positive integers has 16 survivors after four steps.

The rounded integers satisfy u₀ = n and uᵢ₊₁ = floor((5uᵢ+1)/3). An integer occurs at step i+1 precisely when 3 divides uᵢ. Equal length-k strings of residues force starting values congruent modulo 3^k. This makes the map from a block of 3^k starts to the ternary words of length k bijective. Only words using the digits 1 and 2 survive.

The theorem `uniform_return` also bounds arbitrary intervals. Given ε > 0 there is a fixed k such that in every interval of length at least 3^k the proportion of positive starts still waiting after k steps is less than ε. Thus the exceptional set has upper Banach density zero. A single exceptional integer would still matter.

## What remains open

An infinite survivor would give signs σᵢ in {−1,1} with 3uᵢ₊₁ = 5uᵢ + σᵢ. Intersecting nested intervals gives a > 0 with |a(5/3)^i − uᵢ| ≤ 1/2 for all i. Put x = 2a/3. Then x(5/3)^i lies within 2/5 of the odd integer wᵢ = (2uᵢ+σᵢ)/3. After halving, all fractional parts lie in [3/10,7/10].

The real hypothesis H1 asks for arbitrarily close visits to the odd centers. Lean proves that an error at most 1/(2·5^c) at step j forces 3^c to divide wⱼ. Expanding the recurrence, this forces 3^(j+c+1) to divide

    2 (5^j n + ∑_{i<j} 3^i 5^(j−1−i) σᵢ) + 3^j σⱼ.

H2 asks for a bound on that excess divisibility for each fixed n in the four assigned residue classes. It concerns finite sign choices only. Both H1 and H2 are open. The reduction proves the implication from them to the requested step.

## Reproduction

With the upstream Lean environment prepared, run `bash tools/check.sh reductions/oeis-a365367.R1.H2.R2.lean verdict.json`. See the [checker input](checker-input.json), [verdict](verdict.json), and [axiom audit](audit-axioms.txt).

Two independent Python checks use exact integers. Run them from this directory.

* [sanity43.py](sanity43.py) tests all 49,384 assigned starts through 1,000,000. The latest first multiple of 3 occurs at index 31 for n = 383311, giving a return on step 32. It also tests finite approximations with a stricter center threshold than H1. See [results](sanity43.json).
* [tails43.py](tails43.py) checks 48 translated blocks and the family n = (3^m−1)/2 for 4 ≤ m ≤ 100. This family illustrates why a bound in H2 can depend on n. See [results](tails43.json).

