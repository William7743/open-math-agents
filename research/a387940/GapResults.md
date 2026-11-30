# A387940: which square-root offsets recur?

The [OEIS entry](https://oeis.org/A387940) defines `a(n)` as the smallest squarefree semiprime `k` for which `n²+k` is square. The [Left to Solve step](https://lefttosolve.com/p/oeis-a387940.R1.H2) asks whether such a value exists for every `n>300`. That universal existence claim remains open. The results here determine exactly which offsets recur among inputs with defined values.

## Main result

Write `t = sqrt(n²+a(n)) − n`. Fix any arithmetic progression `n ≡ r (mod M)`, where `M>0`. For each positive integer `t`, the following table gives necessary and sufficient conditions for this **exact first offset** to occur at arbitrarily large inputs in the progression.

| Offset | Condition |
| --- | --- |
| `t = 1` | `gcd(2r+1,2M)` is one or a prime. |
| `t > 1` | `t` is prime and `gcd(2r+t,2M) = 1`. |

In particular, for every odd prime `p` there are infinitely many inputs with `a(n)=p(2n+p)`. In **every** arithmetic progression, arbitrarily large offsets each recur infinitely often. Consequently, defined values of `a(n)/n` exceed any prescribed bound at arbitrarily large inputs of that progression. For example, along `n ≡ 4 (mod 9)` the direct offset 1 is impossible because `9 | 2n+1`, while offset 5 occurs infinitely often.

The main declarations are `GapSpectrum.recurs_iff`, `GapSpectrum.first_iff_least`, `GapConsequences.every_odd_prime_is_first` and `GapConsequences.unbounded_ratio`. The least-value statement uses the original set of natural numbers satisfying `Squarefree k ∧ k.IsSemiprime ∧ IsSquare (n^2+k)`.

## Proof

The square difference is `t(2n+t)`, strictly increasing in `t`. For `n>0` and `t>1`, it is a squarefree semiprime precisely when `t` and `2n+t` are prime. This criterion also explains the common-divisor obstruction in the table. If `2r+t` shares a factor with `2M`, every prime of the form `2n+t` in that class must divide `2M`.

For sufficiency fix a target prime `P` that passes the gcd test. Starting with the given progression, pass to successive subprogressions where every smaller translate `2n+j`, for `0 ≤ j < P`, is divisible by a nontrivial square. At every step preserve coprimality of the target translate with its progression modulus. Concretely, on `n=b+Dv`, put `K=P!`, `d=2DK+1`, `z=(2b+j)K(2DK+2)`. The new base is `b'=b+Dz` and the new step is `Dd²`. The identity `2b'+j=(2b+j)d²` blocks this offset on the entire subprogression. Since `P−j` divides `K` and `d` is coprime to `K`, the target `2b'+P` stays coprime to `d`. Its old coprimality modulo `2D` also persists. Dirichlet's theorem supplies arbitrarily large primes on the surviving target progression. At those inputs `P` is the first admissible offset. See `GapFirst.lean`.

For `t=1`, the common divisor `g=gcd(2r+1,2M)` must be one or prime, because any proper divisor of a semiprime is one or prime. When `g` is prime, divide both the residue and modulus by `g` and use Dirichlet to supply the other prime factor. When `g=1`, take distinct primes in the classes `1` and `2r+1` modulo `2M` and use their product. See `GapUnit.lean`.

The block construction also yields arbitrarily large soluble starts of consecutive intervals of any prescribed length on which every offset up to any prescribed cutoff fails at every input. Solubility is proved at the start of each such interval. See `GapConsequences.soluble_starts_of_hard_blocks`. A separate construction in `GapProgression.lean` ensures that all small primes divide the gap `2n` simultaneously and that the direct case fails, while still producing a prime-pair solution.

## Finite check

The sieve computes the least offset for each input from 1 through 1,000,000 and reproduces all 10,000 values in [Robert Israel's OEIS b-file](https://oeis.org/A387940/b387940.txt). Exactly 328,565 of the million inputs use the direct offset. The largest first offset in the scan is 503, first attained at `n=757492`. `GapExample.least_value` separately certifies in Lean that `a(757492)=762289961`. It checks the two primes at offset 503 and verifies a finite divisor certificate for all smaller prime-pair candidates. The million-input range is a Python computation.

## Reproduction

Use Lean 4.33.1 with the Mathlib revision pinned by [formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Copy the files from this directory into the checkout root with Mathlib built. The Lean sources depend only on Mathlib and each other.

```sh
for m in GapClassification GapBlocks GapFirst GapDensity GapUnit GapSpectrum GapConsequences GapExample GapProgression; do
  lake env lean -DwarningAsError=true -o ".lake/build/lib/lean/$m.olean" "$m.lean" || exit 1
done
python3 GapScan.py
```

To compare with the OEIS data, save the linked b-file and run `python3 GapScan.py --b-file b387940.txt`. The scan uses the Python standard library. `Verification.txt` contains the axiom audit from a clean replay and the numerical scan output.
