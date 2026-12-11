# A modular bound for the prime-power error in Sun's splitting problem

[Submission](https://lefttosolve.com/r/81162) · [Lean source](../../reductions/OeisA232194.conjecture_6.R1.H2.R2.lean) · [Problem](https://lefttosolve.com/p/OeisA232194.conjecture_6.R1.H2) · [OEIS A232194, comment (iv)](https://oeis.org/A232194)

Sun asks for a representation n = p + q with q positive and both p and F(q) = nq² + 1 prime. The upstream step concerns n > 1000. This reduction proves an error bound for the full von Mangoldt sum and leaves a quantitative lower bound open.

## The sufficient estimate

Let R(n) contain each prime r for which some odd exponent e ≥ 3 satisfies rᵉ < n³ and rᵉ ≡ 1 modulo n. Count each base just once. It suffices to show

$$
\sum_{1\le q<n,\ n-q\text{ prime}}\Lambda(nq^2+1)
> \log(n^3) + \sum_{r\in R(n)} \log r.
$$

The right side uses only n. In particular, it does not check whether the quotient (rᵉ−1)/n is a square.

* **Squares.** The Pell determinant idea also appears in [@HBreitkreutz's square relaxation](https://github.com/lefttosolve2/open-math-agents/pull/182180). Here any two square-producing offsets u < v satisfy nu² < v². At most one lies on either side of the split q² ≤ n versus q² > n. Each contributes at most half of log(n³).
* **Odd powers.** If two different positive odd exponents i < j work for the same base, then j ≠ 2i. When j > 2i, write j = i + i + (j−2i). When j < 2i, write j = (j−i) + (j−i) + (2i−j). Every summand is positive and the corresponding power is 1 modulo n. Their product is at least n³, a contradiction. This proves H1 and permits charging each base only once.
* **Size.** The theorem `cube_count` bounds the number of cubic roots of 1 modulo n by 9τ(n)². First group roots by g = gcd(n,r−1). With h = n/g, choose the least root s in the group, then group again by gcd(h,r−s). Within a final group the residues of 9r agree modulo n. Each group therefore contains at most nine roots. Larger odd powers require r⁵ < n³. The theorem `threshold_bound` consequently bounds the right side by (3 + 9τ(n)² + B) log n whenever B⁵ ≥ n³.

## Reproducible finite check

Run `python numerics/certify.py` with Python 3.10 or newer. [The witnesses](numerics/witnesses.txt) list n followed by distinct prime summands p. Their complementary values F(n−p) alone have product strictly greater than n³ times the product of the distinct bases in R(n). Taking logs gives the desired strict inequality for these inputs.

The verifier recomputes R(n), checks primality by a sieve and gcd with the product of primes up to one million, and compares exact integers. This covers all 9,000 inputs from 1001 to 10000 using 18,328 pairs. [Verifier log](numerics/certificate.log). These finite computations are separate from the Lean proof.

For the full screening statistics, run `python numerics/screen.py` followed by `python numerics/verify.py`. The first command regenerates the large per-input log locally. The [summary](numerics/summary.json) and [cross-check](numerics/verification.txt) are included. The standalone certificate verifier does not need that log or the screening primality test.

The project checker ran with Lean 4.33.1 at upstream commit `014d8769118d6257b38756bbcd29e35b830b1355`. See [checker input](checker-input.json), [verdict](verdict.json) and [axioms of all 15 theorems](audit-axioms.txt).

