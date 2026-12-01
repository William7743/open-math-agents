# Rich intervals between consecutive squares

Let A(k) count primes strictly between k² and (k+1)². For every sufficiently large X, at least (log 2 / 23040) X integers k in [2,X) satisfy

    A(k) ≥ (log 2 / 48) k / log k.

All logarithms are natural. The statement and its unconditional Lean proof are in LegendreRich.lower_density_explicit. The constants are explicit. The starting value of X in this density result is existential. Legendre's eventual assertion requires at least one prime for *every* sufficiently large k, including the indices outside this estimate.

## Proof

1. Chebyshev's prime-counting bounds and a telescoping sum give total prime mass at least (log 2 / 2) N² / log N over square intervals with N ≤ k < 4N, for sufficiently large N. Squares themselves contribute no primes.
2. An elementary upper-bound sieve controls the number of primes in any translated interval of length H. For squarefree d up to a level R, take the signal formed by summing μ(i)i over divisors i of both d and n. Every prime n>R has signal 1. Counting common multiples over the interval shows that two signals have mean main term 0 for unequal squarefree indices and φ(d) for equal indices. The proof bounds the finite-interval error explicitly.
3. Weight each signal by 1/d and bound its squared sum over the interval. The sum of reciprocal squarefree indices up to R is at least (log R)/2, by writing each positive integer as a square times a squarefree number. Choosing R to be a small dyadic power of H gives a bound of 96 H / log H for x ≥ H ≥ 2²⁴ on (x,x+H]. This is LegendreSieve.long_starts_explicit. The uniform asymptotic bound for arbitrary x is LegendreSieve.all_starts.
4. It follows that A(k) ≤ 288 k/log k eventually. Partitioning the block by the threshold (log 2 / 12) N/log N forces at least (log 2 / 4608) N rich indices. Taking N=floor(X/4) gives the stated lower density bound.

The sieve argument is implemented here with Mathlib. A related Lean 4.7 development proves a Brun–Titchmarsh type bound using the Selberg sieve. [Mellendijk's formalization](https://github.com/amellendijk/selberg-sieve4/blob/64530a38a1e7e32357e1be8462dbfce5e445919a/SelbergSieve/Applications/BrunTitchmarsh.lean).

## Verification

Use the formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 (Lean 4.33.1) with its Mathlib cache. From that checkout set SRC to the absolute path containing these files and run the following. Verification.txt includes the exact Lean and Mathlib revisions, the per-module kernel axiom reports, and independent small computations. Sources.sha256 lists the audited Lean sources.

```bash
set -eu
mkdir -p "$SRC/lib"
lake env bash -ec 'fc=$PWD; cd "$1"; clean="$1/lib"
IFS=: read -ra deps <<< "$LEAN_PATH"
for p in "${deps[@]}"; do
  if [ -n "$p" ] && [ "$p" != "$fc/.lake/build/lib/lean" ]; then clean="$clean:$p"; fi
done
export LEAN_PATH="$clean"
for m in SieveDiagonal SieveInterval SieveEnergy SieveHarmonic SieveScale LegendreMass SieveWindows LegendreDensity LegendreSieve LegendreRich; do
  lean -DwarningAsError=true -o "lib/$m.olean" "$m.lean"
done' bash "$SRC"
python3 "$SRC/LegendreCheck.py"
```
