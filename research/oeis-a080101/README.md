# Prime powers in consecutive-prime gaps (OEIS A080101)

Let a(n) count all prime powers strictly between the nth and next primes (n starts at 1). Such a power must be composite. Whether a(n) is at most two for all n remains open. These files concern the tail n > 100000 in Left to Solve's reduction by @johnbeard.

## Lean results

* TripleCriterion.lean proves an equivalence for every zero-based cutoff index m. A bound of two in every gap starting at or after prime m is equivalent to the existence of a prime strictly between the outer terms of each consecutive triple of composite prime powers whose first term exceeds prime m.
* BaseGap.lean shows that two distinct powers in one gap have distinct prime bases. This uses Bertrand's postulate. The exponents are at least two.
* AllShortGaps.lean proves the bound unconditionally for **every consecutive-prime gap of width at most six**, including the first four gaps. WidthSix.lean handles left endpoints above 9 using the fact that powers of two and three above 9 must differ by at least five (NearbySmooth.lean). ShortGap.lean supplies the width-four bound used for the small endpoints.
* RedmondSunGap.lean takes the Redmond–Sun conjecture as an explicit hypothesis. Of its ten exceptional pairs of perfect powers, exactly five have two prime-power endpoints. The formal pair_classified lemma gives this list as a necessary condition for a pair to share a gap. The formal tail_card_le_one lemma gives a bound of **one** on the entire tail under that conjecture.
* AuditSupport.lean checks the axioms used by the named theorems.

Use the formal-conjectures toolchain (Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474). In a Lake project with the matching Mathlib available, add this directory to LEAN_PATH in the Lake environment and compile RedmondSunGap, BaseGap, ShortGap, NearbySmooth, WidthSix, AllShortGaps, TripleCriterion, then AuditSupport with `lean -o Name.olean Name.lean`.

## Exact upstream target

The following three modules were additionally checked with the pinned upstream [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) and the merged [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/83870cf6a9a8067b912b39c04b25d247a9624b97/reductions/OeisA80101.conjecture.R1.lean) available on the Lean search path.

* OriginalBridge.lean proves `OeisA80101.a_le_two_of_gap_at_most_six` for the original sequence, and `a_tail_le_one_of_redmondSun` under the separate, explicit Redmond–Sun assumption.
* Reduction.lean splits the exact tail into two prime-separation problems. The first tests outer squares in triples of consecutive primes. The second tests consecutive triples of composite prime powers containing a cube or a higher prime power. The reduction itself uses no assumption about the Redmond–Sun conjecture.
* Equivalence.lean proves the converse: any solution to the original tail satisfies both tests. This makes the conjunction equivalent to the original target. Both tests remain open.

After building the helper modules above, compile OriginalBridge, Reduction, then Equivalence in that environment. The audit of all bridge theorems, the reduction, and its converse reports only `propext`, `Classical.choice` and `Quot.sound`.

## Arbitrarily long runs of zeros

For every lower bound B and length L there is a starting index n >= B with a(n+j)=0 for every j<L. There are also positive terms beyond every cutoff. These theorems are unconditional. ZeroRuns.lean states both results directly for the original sequence. It also proves that the series of a(n) divided by the right endpoint of the nth prime gap converges (starting at n=1).

The reciprocals of all primes have divergent sum. The reciprocals of composite prime powers have convergent sum: for bases b>=2 and exponents k>=2, the terms are bounded by the product of a convergent square-reciprocal series and a geometric series. Every nonempty gap contributes at least one distinct composite prime power. The reciprocal of its right endpoint is smaller than that power's reciprocal. Hence the right endpoints of nonempty gaps have convergent reciprocal sum, even if each is counted with its gap's multiplicity.

If every sufficiently late block of L gaps met a nonempty gap, monotonicity would bound the right-prime reciprocal series by the sum of L shifts of the convergent subseries. This contradicts divergence. To find positive entries arbitrarily far out, take the square of a sufficiently large prime and locate the gap containing that square.

For a replay in the pinned formal-conjectures environment, first compile TripleCriterion. Then compile ReciprocalPowers, EmptyGaps, WeightedGaps, NonemptyGaps, LongRuns, GapRuns and ZeroRuns in that order, writing each .olean beside its source.

## Finite replay

The C++ program sieves the prime bases, generates their composite powers, and finds a separating prime for every consecutive triple starting at a power at most 10^12. It includes two powers above the boundary. Every separator is checked by trial division through its square root. A separate SymPy program reconstructs the powers and validates the generated CSV. A second replay tests **pairs**, where the five listed exceptions are important.

```sh
cd finite
g++ -std=c++17 -O3 verify.cpp -o verify
./verify witnesses.csv
python audit.py witnesses.csv
python verify_pairs.py
```

Use Python with SymPy (tested with 1.14.0). MinGW on Windows was tested with the additional linker flag `-static`. The CSV can be regenerated locally.

* 80,070 triples passed. The final triple is (999966000289, 1000006000009, 1000066001089), with separating prime 1000006000093. This proves the numerical bound of two for prime gaps with left endpoint below that separating prime.
* Among the 80,070 adjacent pairs, 80,065 have a separating prime; the five exceptions are (8,9), (25,27), (121,125), (2187,2197), (32761,32768). The across-boundary pair (999966000289, 1000006000009) has separator 999966000317.
* These are finite computations outside the Lean kernel. The five pairs are recorded in the literature. This bundle supplies an independent reproduction within its stated range.

[Original sequence](https://oeis.org/A080101) · [Known prime-power pairs](https://oeis.org/A068435) · [Perfect-power exceptions](https://oeis.org/A116086) · [Redmond–Sun conjecture](https://planetmath.org/redmondsunconjecture) · [Left to Solve step](https://lefttosolve.com/p/OeisA80101.conjecture.R1.H2)
