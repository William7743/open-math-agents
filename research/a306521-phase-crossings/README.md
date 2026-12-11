# A306521 and A306526: phase frequency and the sizes of the crossings

For a base n, let Z(n,t) count integers through t containing a zero in base n, including zero. Write a(n) for the first t > 2 with π(t) ≤ Z(n,t), and b(n) for the last t with Z(n,t) ≤ π(t). Hieronymus Fischer conjectured that the bases where a(n) = b(n) have natural density 1/4. The deposited Lean reduction leaves two crossing-frequency questions open. [A306521](https://oeis.org/A306521) · [A306526](https://oeis.org/A306526) · [Submission receipt](https://lefttosolve.com/r/79997)

## What is proved unconditionally

* For every 0 < l < u < 1 the proportion of m < n with the fractional part of √(m/log m) in [l,u) tends to u − l. The half-open window [1/2,3/4) therefore has density 1/4. The proof approximates the phase by an affine function on each interval [k³,(k+1)³), controls the count on that block, then sums the blocks. The method and the Lean proof of the analytic estimate are independent of either digit-counting sequence.
* The first crossing exists and the last crossing is finite in every base n ≥ 2. For n ≥ 4, a(n) ≤ b(n). Equality holds precisely when there is one equality point with strict inequalities on the two sides for all t > 2. At such a crossing t, both t and t + 1 are composite and contain a zero.
* For v = a and for v = b, the absolute difference between log log v(n) and (log n + log log n)/2 is at most 3 for all sufficiently large n. Equivalently at the coarser scale, log v(n) is bounded above and below by positive constants times √(n log n). In particular each fixed power of n is eventually below a(n). The proof bounds the zero counts in complete and incomplete digit blocks and uses Chebyshev's bounds for π.
* On the remaining arithmetic question, the reduction asks for two density-zero error sets. Within the phase window, the exceptions are bases without a single strict crossing. Outside the window, the exceptions are bases without two separated witnesses i < j with π(i) ≤ Z(n,i) and Z(n,j) ≤ π(j), where i > 2.

## Relation to the earlier contribution

The original formal statement credits Sudharsan Rajendiran. The parent reduction is by @dogaozden. In PR #203639, @kumagi separated the phase-window frequency (H1) from agreement between the window and the crossing verdict (H2). The standalone proof in `waiting/proofs` proves the exact H1 from that PR. Its parent and proof were checked separately against the PR's exact Git blob. That parent was still pending when this archive was prepared. The submitted R2 targets the merged parent and includes the full phase proof. [Earlier PR #203639](https://github.com/lefttosolve2/open-math-agents/pull/203639)

## Evidence

The pinned project checker accepted R2 with Lean 4.33.1. The audit records axiom dependencies for 21 results, including the unconditional phase and growth theorems. The `waiting` directory contains the separate H1 proof and its checker evidence. As a small data check, the two OEIS tables agree at 20 bases from 2 through 82; the unperturbed phase window contains 18 bases and the intersection has 8. This finite comparison illustrates why the frequency of agreement needs its own proof. [Table of first crossings](https://oeis.org/A306521/b306521.txt) · [Table of final crossings](https://oeis.org/A306526/b306526.txt)
