# Certificates for the even-input step of A234809

For every even (n) from 428 through 1,000,000 there is a prime (s>5) such that (5s<n), (n-s-4) is prime, and (2s+9) is prime. Thus the smaller prime in the semiprime representation can be fixed at 5 throughout this interval. The preceding even input, 426, has no such witness.

From the project's pinned formal-conjectures checkout, place these files in the checkout root and run:

```sh
python3 SunMaskGen.py
lake env lean -o .lake/build/lib/lean/SunMaskPrime.olean SunMaskPrime.lean
lake env lean -o .lake/build/lib/lean/SunMaskCover.olean SunMaskCover.lean
lake env lean SunMillion.lean
```

The generator uses Python's standard library. Its output has SHA-256 `e6f151feaad5297cc8cfbf6ae30e9789c0fe9881970a3ac3a22cd537f75dac31`. Lean checks that every set bit in the proposed prime table avoids every possible least prime divisor of a composite. A second bit mask covers the even inputs with shifted primes, cutting off each shift below the strict product threshold. The generator supplies data and is outside the proof's trust base.

`SunLocalGeneral.lean` characterizes the congruence obstructions for any fixed odd smaller factor. `SunRigidity.lean` shows, using Dirichlet's theorem, how to isolate any admissible offset in any specified finite window. It also proves that eventual coverage using 5, even with the prime (n-1) shortcut, would imply infinitely many prime pairs (s,2s+9). Run either file with `lake env lean`. The global covering problem remains open.

