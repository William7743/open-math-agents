# Binomial constraints for equal factorial products

[Signed reduction](https://lefttosolve.com/r/80661) · [Lean source](../../reductions/oeis-a108068.R1.H2.R2.lean) · [OEIS A108068](https://oeis.org/A108068)

**Status.** This is a conditional reduction of the upper-bound step. Both binomial obstructions remain open. The chain estimates below are unconditional.

## What the kernel checked

List different representations of a fixed product with positive indices in increasing order of their smaller index. In a transition from (a,b) to (c,d), with a < c ≤ d, put h = c − a and k = b − d.

* `power_window` gives d^k < c^h and a^h < b^k. In particular h > k > 0. Applying these inequalities on both sides of a middle pair gives a strict decrease of h/k along the chain (`curvature`).
* `digit_drift` gives sₚ(c) + sₚ(d) − sₚ(a) − sₚ(b) = h − k in every prime base p. Here sₚ counts digits with multiplicity by summing their values.
* Put r = h − k. Then C(b,k) = C(c,h) · (k+1)···(k+r). In particular r! · C(c,h) divides C(b,k). By Kummer the two factors together use at most floor(logₚ b) powers of each prime p (`shared_budget`).
* At p = 2 the factorial alone contributes at least floor(r/2). Apply this to the first and last points. Each successive step increases the index sum by at least one, so a chain of positive sorted pairs with largest index B has at most 2 floor(log₂ B) + 2 points (`chain_budget`).

For example, (1,10) and (6,7) both give 10!. Here h = 5, k = 3 and r = 2. The binomial equation reads 120 = 6 · 4 · 5. The binary weights increase from 3 to 5.

## Remaining questions

H1 asks whether every screened triple starting with a = 1 fails at least one adjacent binomial identity. H2 asks the corresponding question for an interior quadruple with a ≥ 2. The tests use all pairs for the bounds and all triples for the slope condition. Only consecutive points need the exact binomial identities. Index zero and order are handled separately by the counting argument adapted from [@YevhenDiachenko0](https://github.com/lefttosolve2/open-math-agents/blob/5be196a879ac03c3be28d7219e84b6ed275ec841/proofs/oeis-a108068.R1.H2.R1.H1.lean) for [@John-A-McMahon's reduction](https://github.com/lefttosolve2/open-math-agents/blob/5be196a879ac03c3be28d7219e84b6ed275ec841/reductions/oeis-a108068.R1.H2.R1.lean).

## Reproduction

The parent commit pins the checker. With the repository's Lean environment set up, run `bash tools/check.sh reductions/oeis-a108068.R1.H2.R2.lean verdict.json`. Compare [the checked digest](checker-input.json), [the verdict](verdict.json) and [the axiom report](audit-axioms.txt). The audit covers 19 declarations including the conditional main theorem.

Run `python3 sanity41.py` in this directory for the separate [finite check](sanity41.json). For 1 ≤ a ≤ b ≤ 500 there are 125,250 pairs and 31 two-point collisions. No three-point group occurred. The finite run therefore did not exercise curvature. The script separately checks the six ordered representations of 720 allowing zero.

