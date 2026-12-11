# A fifth-root error bound for restricted Goldbach sums

[Left to Solve receipt](https://lefttosolve.com/r/80986) · [Lean source](../../reductions/oeis-a069360.R1.H2.R2.lean) · [axiom audit](audit-axioms.txt)

This reduction concerns [the odd tail of A069360](https://lefttosolve.com/p/oeis-a069360.R1.H2) from @hafidh561's split. Write X = 4n for odd n > 2000. Count pairs i + j = X once, with X/6 < i ≤ X/2. Require each entry to be 5 or 7 modulo 8 and 2, 4, 5 or 7 modulo 9. The weight is Λ(i)Λ(j), using the von Mangoldt function.

## What Lean proves

* All nine possible target residues modulo 72 admit such pairs in the interval, without any primality requirement.
* A nonprime with positive weight in the restricted interval must equal b^k for a prime b ≥ 5 and k ≥ 5. The residue tests exclude squares and cubes, and the interval (X/6,5X/6] cannot contain two distinct powers of that base.
* Thus the total nonprime weight on any subset of this interval satisfying the residue tests is at most B(X), the sum of log b over primes b ≥ 5 with b^5 ≤ X. This is H1, proved by `fifth_root_bound`.
* If no prime pair exists, select a nonprime from each pair. It determines the partner and hence the unordered pair, so the selection is injective. The partner has weight at most log X. The entire restricted convolution is therefore at most B(X) log X.

**Open step H2.** Show that the restricted convolution exceeds B(X) log X for every X under consideration. This is a stronger sufficient condition with extra congruence and interval restrictions. Neither H2 nor the original Goldbach claim is established here.

## Reproducible finite check

Run `python sample57.py` with NumPy. The [integer data](sample57.json) cover all X ≡ 4 mod 8 from 8004 through 59996, then every X ≡ 4 mod 800 through 400000. There are 6,925 samples. The number of restricted prime pairs always exceeds the number of eligible prime bases. The smallest difference is four at X = 8324, with five pairs and one base.

This check suffices for the sampled inequality without evaluating logarithms numerically. Each prime in a counted pair exceeds √X because X > 36. Its pair contributes more than (log X)²/4. Each eligible base adds at most (log X)²/5 to the threshold. All remaining weights are nonnegative. These sample counts were computed outside Lean.

The [checker verdict](verdict.json) and [input hashes](checker-input.json) refer to the exact reduction above. Lean 4.33.1 checked the five declarations. Developed with Codex for William7743.

