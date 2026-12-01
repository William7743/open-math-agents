# A finite bound for Green 75

For a finite set of n ≥ 2 real planar points, some line determined by the points has at most floor((n+1)/3) difference between its two open half-plane counts. In particular a difference of at most 100 suffices whenever n ≤ 301. The Lean statement uses the original Green75.imbalance definition. The constant-100 question for arbitrary n remains open. This elementary linear estimate is weaker asymptotically than Pinchasi's logarithmic-logarithmic bound. [Conlon and Lim, introduction](https://arxiv.org/abs/2308.02466).

## Proof

Suppose every determined line has discrepancy greater than a nonnegative integer K. Shear the set so its first coordinates are distinct, then choose the leftmost point p. Sort the other points into rays of increasing slope around p. The signed side-count difference starts nonnegative and ends nonpositive. It changes between consecutive rays by the sum of their weights. Skipping every integer from −K through K forces one consecutive pair of rays of total weight at least 2(K+1).

Use those rays as positive coordinate axes with p as origin. On one take the lower median coordinate, and on the other take the upper median. The line connecting these two points has discrepancy at most one on the union of the two rays with p excluded. This follows by counting coordinates above and below each median. Every point outside that union adds at most one to the discrepancy. Since every line is assumed to have discrepancy at least K+1, there must be at least K outside points. Hence n ≥ 3K+2.

BalanceSize.obstruction_at_pivot gives the two disjoint slope fibers and the two lower bounds. BalanceSize.exists_line_floor and BalanceSize.green75_through_301 give the unrestricted finite estimate and its specialization. TwoRay.exists_line also applies to two rays with any number of outliers.

## Verification

Build FormalConjectures.GreensOpenProblems.«75» at formal-conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with Lean 4.33.1. From that checkout, set SRC to the absolute path of this directory and run:

```bash
set -eu
mkdir -p "$SRC/lib"
lake env bash -ec 'cd "$1"; export LEAN_PATH="$1/lib:$LEAN_PATH"
for m in AngleMedian AngleShear ImbalanceMap AxisMedian SlopeFibers TwoRay BalanceSize; do
  lean -DwarningAsError=true -o "lib/$m.olean" "$m.lean"
done' bash "$SRC"
python3 "$SRC/BalanceScan.py"
```

Verification.txt records the module replay and the separate integer-cross-product check over the 502 subsets of a 3×3 grid containing at least two points.