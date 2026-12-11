# A half-sum test for the Erdős–Moser equation

[Submission](https://lefttosolve.com/r/80454) · [Lean file](../../reductions/ErdosMoser.erdos_moser_conjecture.R1.H2.R3.lean) · [Checker verdict](verdict.json) · [Axiom audit](audit-axioms.txt)

This is a **conditional reduction** of the even-exponent step in [@jagong-cmu's reduction](https://github.com/lefttosolve2/open-math-agents/blob/33021199f1db067f24da406207907733fb8b0a26/reductions/ErdosMoser.erdos_moser_conjecture.R1.lean). The Erdős–Moser conjecture remains open. Codex prepared the Lean proof and supplementary computation for William7743.

## What the Lean kernel checks

Suppose the sum of the kth powers of the positive integers below m equals mᵏ, with k positive and even and m positive. The parity argument in [@rickmanelius's reduction](https://github.com/lefttosolve2/open-math-agents/blob/33021199f1db067f24da406207907733fb8b0a26/reductions/ErdosMoser.erdos_moser_conjecture.R1.H2.R1.lean#L217) gives odd m. The file credits the reused lemmas. For background on helpful pairs and forced divisors, see [Moree, §5](https://pure.mpg.de/pubman/item/item_3121142_3/component/file_3121143/Moree_Moser_oa_2013.pdf#page=10). Substantially larger divisibility bounds are known in the literature.

Take an odd prime p and put r = k mod (p−1), with r ≥ 2. For b from 1 to p−1 check that the sum of the rth powers below b differs from bʳ modulo p. This forces p to divide m by periodicity. That leaves b = 0, where both sides vanish.

For p dividing m, write k = pᵃt with p not dividing t. Expand (m+x)ᵏ modulo m pᵃ⁺¹. Every term of degree j ≥ 2 in m vanishes because j times the binomial coefficient is divisible by k and the p-adic valuation of j is at most j−2. Pair i with m−i and separately pair 2i with m−2i, for 1 ≤ i ≤ (m−1)/2. Subtracting 2ᵏ times the first sum from the second leaves a multiple of the half-sum with coefficient m k 2ᵏ⁻¹. Cancel m pᵃ before reducing modulo p. Consequently

$$\sum_{i=1}^{(p-1)/2}i^{r-1} \equiv 0 \pmod p.$$

A nonzero half-sum therefore eliminates this entire exponent class, even if p divides k. See [half_divides](../../reductions/ErdosMoser.erdos_moser_conjecture.R1.H2.R3.lean#L386) and [obstruct](../../reductions/ErdosMoser.erdos_moser_conjecture.R1.H2.R3.lean#L497).

Nine pairs, each checked in Lean, imply the chain 2 → 4 → 12 → 24 → 120 of divisors of k. This [divisibility theorem](../../reductions/ErdosMoser.erdos_moser_conjecture.R1.H2.R3.lean#L514) uses neither open hypothesis.

## What remains open

The least positive n failing to divide k must be a prime power at least 7. For each such n, seek one period M divisible by 120 and all integers through n. In that period every multiple t of 120 and of all positive integers below n, with n not dividing t, needs a successful pair (p,r) with p−1 dividing M and t congruent to r modulo p−1. Then the same pair works for every exponent congruent to t modulo M.

[H1 and H2](../../reductions/ErdosMoser.erdos_moser_conjecture.R1.H2.R3.lean#L574) ask for such finite covers for every prime and every higher prime power respectively. Both are sufficient conditions in the reduction. Their uniform existence has not been proved. A failed search at one period does not disprove either condition.

## Reproducible supplementary computations

With Python 3.12 and assertions enabled, run the following commands in this directory.

```sh
python verify_periods37.py
python cascade37.py
```

The [independent verifier](verify_periods37.py) reads [the finite covers](periods37.json) without running the [search](periods37.py). It checks that every required residue class occurs, tests primality by trial division and recomputes all powers by binary exponentiation. Through n = 100 there are **30 nonvacuous steps, 1,074 residue classes and 1,069 distinct pairs**. The largest auxiliary prime is 43,777. For example, n = 7 uses M = 840 and covers t = 120, 240, 360, 480, 600, 720. The step n = 8 is vacuous because 8 divides 120.

The [small-prime experiment](cascade37.py) separately checks a table of 37 pairs with p ≤ 101 against every positive even exponent through 50,000. Neither Python computation enters the Lean kernel proof. The computations test the method and make no claim of a new numerical record.

