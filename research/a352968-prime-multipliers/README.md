# Prime multipliers in A352968

[Site submission](https://lefttosolve.com/r/80241) · [Lean file](../../reductions/oeis-a352968.R2.H1.R1.lean) · [Checker verdict](verdict.json) · [Axiom audit](audit-axioms.txt)

This is a **conditional reduction** of the strict-peak step of [@i-qedaudit's R2](https://lefttosolve.com/r/21755) for [Scott Shannon's A352968](https://oeis.org/A352968). The permutation conjecture remains open here. Codex prepared the formalization and computation for William7743.

## What the proof establishes

At a prime entry `q = a(i)` with `i ≥ 4`, write the smaller of the two preceding terms as `cq` and the next two terms as `qr` and `qs`. Lean proves that these are integer multipliers and that `2 ≤ r < s`.

**Every positive integer below s has occurred by position i + 3.** For each such d other than r, the product qd has already appeared by position i. For d > 1 it entered before q. Its selection had to use a prime dividing d, because using a prime dividing q would have selected q or something smaller. Thus d itself had already occurred. If r is still absent after the two followers, their minimum qr forces r next.

Consequently, unbounded r, as asked about in the OEIS comments, would imply the permutation conjecture. Even unbounded s suffices. A separate theorem shows that if s exceeds a particular prime infinitely often, all positive multiples of that prime occur.

## The two open estimates

Let h count the integers d from 2 through c for which qd has not occurred by position i. The submitted reduction asks for both of the following.

1. The values of `max(c,s)` at prime entries are unbounded.
2. For each fixed integer `b ≥ 2`, all sufficiently large strict records of c at prime entries satisfy `b^(h+1) ≤ c`.

Why does this work? If m ≥ 2 is absent just before q, every power of m with positive exponent up to the cutoff contributes a missing product. Otherwise an earlier selection of that product would have exhausted all smaller multiples of a prime dividing m, including m itself. Counting powers gives `c < m^(h+1)`. With b = m, a sufficiently large record therefore certifies that m has occurred. A sufficiently large s gives the first certificate directly. Together the estimates imply the full permutation property, which implies the assigned step.

The kernel also checks that 26 is a strict local maximum at position 21, whereas 13 first occurs at position 39. The assigned step allows such a delay.

## Reproducing the finite check

Build and run from this directory with a C++17 compiler.

```sh
g++ -std=c++17 -O3 -DNDEBUG -Wall -Wextra -pedantic ratios32.cpp -o ratios32
./ratios32
```

The [output](ratios32.log) covers ten million terms, cross-checking the first thousand against a direct implementation. At the 330,887 eligible prime positions with both followers available, there were no exceptions to `r = c + 1`, `s = r + 1` or `h = 0`. The first observed maximum triple (9,10,11) occurs at position 508,841, where the five terms are 1,027,924, 513,963, 57,107, 571,070 and 628,177. The computation provides finite evidence only. No output from this program enters the Lean proof.

The parent of this commit pins the upstream statement, reduction and checker. Lean 4.33.1 checked the [exact file identified here](checker-input.json). The separate audit covers all 35 theorem declarations in that file.

