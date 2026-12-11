# Sidon diameter, disjoint translates and a finite obstruction

[Signed submission](https://lefttosolve.com/r/81359) · [Lean source](../../reductions/Erdos30.erdos_30.R1.H2.R2.H1.R1.lean) · [Project checker](verdict.json) · [Axiom audit](audit-axioms.txt)

This is a reduction of the coefficient-one diameter step in [Erdős problem 30](https://www.erdosproblems.com/30). The asymptotic step remains open.

## What is proved

* **A necessary lower limit on the threshold.** A cut of a Ruzsa ruler has 40 points in the integers from 0 through 1318. The desired diameter at size 40 exceeds 1347. Hence any valid threshold K must be at least 41. This gives no upper bound on K.
* **A general identity.** For any finite set of shifts T, let r(x) count translates of A containing x and let S be their union. Let B count ordered pairs of distinct shifts with disjoint translates. Writing k for the size of A and t for the size of T, the identity proved by `shift_energy` is

  ∑ over x in S of (r(x) − c)² + B = kt + t² − t − 2ckt + c²|S|.

  Indeed distinct translates meet at most once. The diagonal contributes kt and exactly B off-diagonal pairs have no intersection.
* **An unconditional case.** Use consecutive shifts starting at zero with t = ⌊k√k⌋. If B ≥ kt, then |S| ≥ k² by the identity at c = √k and the floor error bound. As |S| is at most the diameter plus t, this proves the desired inequality in this regime.

## What remains

For B < kt, H2 asks whether, for all sufficiently large k, the sum over occupied sites of min((r(x) − √k)², k) is at least kt − B. The cap discards the excess contribution of spikes above 2√k. The test also ignores every unoccupied site inside the spanning interval. This is a sufficient condition. It can fail on individual sets even if their diameter meets the target.

## Reproduce the finite search

Run `python sample65.py` with Python 3. The script generates cuts of Ruzsa cyclic sets for 18 primes with selected unit multipliers. It checks positive difference uniqueness and the uncentered identity. It tests a margin a − b√k by comparing integers and saves the failed point sets in [sample65.json](sample65.json).

Among 4,552 tested sets, 582 meet the disjointness criterion, 211 have a spike above the cap threshold, and 12 fail the proposed estimate. The largest observed failure has size 40. These are sample counts, with no inference about the eventual bound.

The 40-point witness is verified independently inside Lean. On these points the residues modulo 41 are distinct and x + 36 ≡ 36 · 6ˣ (mod 41). Equal integer pair sums force equal sums and products of the shifted residues in the field. The unordered residue pairs therefore coincide. Injectivity gives the Sidon property over the integers.

Lean 4.33.1 checked the file against the pinned project dependencies. All 16 audited results use only standard Lean axioms. The finite search is separate from that verification.

