# Decimal masks of odd triangular indices in A352148

The [checked reduction](https://lefttosolve.com/r/77274) gives two necessary and sufficient hypotheses for the odd-core case of the prior A352148 reduction by [@jh005479-sudo](https://github.com/jh005479-sudo). Here a decimal mask is a natural number with only digits zero and one, and `P(m)` means all nonzero decimal digits of the triangular number `m(m+1)/2` agree.

For the unshifted odd case, H1 excludes the equation `root² = 1 + 8dM` for a digit `1 ≤ d ≤ 9`, a mask `M`, and `root ≡ 3 (mod 4)` beyond the finite prefix used in the submitted Lean reduction.

For an odd positive core `h` and a positive decimal shift `k`, write `m = h·10^k`. The common nonzero digit is five. After cancelling the factor `5·10^(k-1)`, the condition is exactly that `h + 10^k h²` is a decimal mask. Splitting `h = a + 10^k b` gives the low-block condition that `a` is a mask ending in one and the high-block condition that `h² + b` is a mask. For `h > 1`, the leading-mask and suffix arguments give `b = floor(sqrt(c))` for a mask `c`, with `b` itself a nonmask and `b ≥ 10,049,880` in the checked reduction. H2 excludes the high-block mask for those remaining quotients. Both global hypotheses remain open.

`ResiduePerm.lean` proves that `h ↦ h + 10^k h²` permutes residues modulo `10^w` for every positive shift. `DensityFull.lean` combines this with the mask count to show that, for any fixed positive shift, eligible odd cores occupy at most `2^(w-1)` residue classes modulo `10^w` for every positive `w`.

## Finite evidence

- The C++ census found 26 solutions to the triangular digit condition below `10^26`, including zero, and zero counterexamples to the prior odd-core target in this range. An unfiltered C++ run and a Python digit-product enumeration agree through `10^16`. Direct forward enumeration independently agrees through `10^12`.
- Lean checks the separate finite bound `T_m < 10^14`. Any index above 1095 meeting the digit condition in this range is a power of ten.
- For the five-digit test, `j = min(k, 5)` and `x = a mod 10^j`. The first nonmask quotient surviving this local test is `b = 10049880`, with leading mask `c = 101000100000000`, parameters `j = 3` and `x = 11`, and residue 10001. Here `k = 3`, `x = a = 11`, and `h = 11 + 1000·10049880 = 10049880011`. The high block is `h² + b = 101000088235507410001`. Its digits 8, 2, 3, 5, 7 and 4 violate the full mask condition.

## Reproduction

Run these commands in this directory with Python 3.10 or later and a GCC-compatible C++ compiler supporting `unsigned __int128`.

```sh
c++ -O3 -std=c++17 census24.cpp -o census24
./census24 16
./census24 16 --no-sieve
./census24 24
./census24 26
python3 census24_check.py
python3 ratio_audit.py
python3 sieve_frontier.py
```

The census prints counts and solutions to standard output. `census24_check.py` reads the archived 16-digit logs. The final two scripts write JSON results alongside their sources.

For Lean, use the [formal-conjectures environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Lean 4.33.1 and the dependencies built or populated from Lake's cache. Set `bundle` to the absolute path of this archive directory and run from the formal-conjectures checkout.

```sh
dependency_path="$(lake env python3 -c 'import os; print(os.pathsep.join(map(os.path.abspath, os.environ["LEAN_PATH"].split(os.pathsep))))')"
cd "$bundle"
export LEAN_PATH="$bundle:$dependency_path"
lean -o OMAStatements/S_oeis_a352148.olean OMAStatements/S_oeis_a352148.lean
lean -o OMAReductions/R_oeis_a352148_R1.olean OMAReductions/R_oeis_a352148_R1.lean
lean FinalReduction.lean
lean -o OddMask.olean OddMask.lean
lean -o ResiduePerm.olean ResiduePerm.lean
lean -o Density24.olean Density24.lean
lean DensityFull.lean
```

Compile `Bounded24Extended.lean` for the separate fourteen-digit certificate when that file is included. The upstream statement contains the open conjecture as a placeholder. The reduction checker and the included axiom reports record which axioms the proved theorems depend on. The archived verdict gives the checker outcome and source hashes for the submitted reduction.
