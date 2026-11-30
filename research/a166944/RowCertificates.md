# A166944 odd-jump certificates

The target is H2 of [reduction R2](https://github.com/lefttosolve2/open-math-agents/blob/c826fb8b9bcca22889766fbe27d1ccc3c5f41905/reductions/OeisA166944.conjecture.R2.lean). For a canonical increment `d(r+2)=r`, it bounds the number of odd indices with `d(n)>1` in the interval `r+2<n≤2r`.

The finite certificate covers every integer `661 ≤ r < 1577311321124677111`. It starts from `a(663)=1983`. Each of 51 stages directly evaluates short prefixes and verifies longer stretches of unit increments by factoring the two neighboring offsets and checking the locations of multiples. Lucas certificates establish primality of the supplied factors. Once the offset lies between twin primes, the recurrence gives a unit tail up to the next canonical point. The doubling-interval bound and the unit tail exclude intermediate candidates. The affine-run and intermediate-increment lemmas in RowTail are adapted from R2.

## Reproduce the finite certificate

Use the project's pinned formal-conjectures checkout with the OEIS 166944 module built. Copy the files in this directory into that checkout's root. The generation scripts require Python 3 and SymPy. Run:

```sh
python3 RowScan.py
python3 RowBuild.py 51
for m in RowCount RowTail RowChunk RowPacked RowChain RowPrimes RowCertified; do
  lake env lean -o ".lake/build/lib/lean/$m.olean" "$m.lean" || exit 1
done
```

The last command audits `RowCertified.bounded`. In a checkout with the imported R2 reduction built, `lake env lean RowExactAudit.lean` checks the result against the original two-filter expression. The Python scripts supply data and candidate certificates. Lean checks the numerical and structural steps.

## Modulo-three identity

`RowFlow.lean` proves a separate identity for every interval. With offset `a(n)-n`, an odd jump divisible by three leaves residue class two. The identity counts arrivals to and departures from this class, including its two endpoint indicators. `RowFlowBridge.lean` expresses the target's original odd-jump count using only jumps not divisible by three and those indicators.

