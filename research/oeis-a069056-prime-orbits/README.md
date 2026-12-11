# A069056 without 3 — from finite supports to prime orbits

[Signed submission](https://lefttosolve.com/r/80932) · [Lean source](../../reductions/oeis-a069056.R2.H2.R1.lean) · [Checker verdict](verdict.json) · [Axiom audit](audit-axioms.txt)

This is a partial result for [OEIS A069056](https://oeis.org/A069056), specifically the no-3 case in [@floleuerer's reduction](../../reductions/oeis-a069056.R2.lean). It uses the Mersenne support argument from [@rongou's reduction](../../reductions/oeis-a069056.R1.H2.R1.lean). The large-prime escape problem remains open.

## What the finite calculation proves

Suppose a finite set of primes contains 2, omits 3 and contains every prime factor of $p^c-1$ whenever it contains $p$. Here $c$ is odd, at least 3, and coprime to 3. For **each** prime divisor $l$ of $c$, the same closure holds for $l$. Any prime divisor of $2^l-1$ has order $l$ for the base 2. Closure under prime factors of $p-1$ therefore forces $l$ into the set.

The Lean theorem `small_support` uses strong induction and a finite table checked by the kernel. Only 25 primes from 5 through 1000 survive the requirement that repeatedly taking prime factors of the predecessor never leads to 3. The theorem `escape_small` eliminates all 25. In particular,

* For 83, the forced chain goes from 83 to 2657 to 42829 using the power rule twice. Then $3$ divides $42829-1$.
* For 89, the Lucas–Lehmer test certifies that $2^{89}-1$ is prime. Its predecessor is divisible by 3.

Thus **every prime divisor of a hypothetical exponent exceeds 1000**. The theorem `finite_case` discharges H1.

## Why the remaining criterion is exact

Fix a prime $l>1000$ congruent to 2 modulo 3. Start at a prime $q$ congruent to 1 modulo $l$ and 2 modulo 3. From any vertex $x$, take zero or more steps to prime factors of the predecessor, ending at $a$. The next vertex can be any prime factor $r$ of $a^l-1$ congruent to 1 modulo $l$.

H2 asks whether such jumps can reach a prime larger than the starting value or a vertex whose predecessor tree contains 3. If so, taking the largest vertex in a finite closed support gives a contradiction. Conversely, if escape fails, collect the reachable vertices and all their predecessor trees. This set is bounded by $q$. Every prime divisor of $a^l-1$ either divides $a-1$ or has multiplicative order $l$ for the base $a$, so the set is closed. This converse is proved in `escape_necessary`.

## Verification

Lean 4.33.1 checked the source with the project's pinned checker. The [input hashes](checker-input.json) identify the exact file. The auxiliary [Python search](sieve52.py) and [output](sieve52.json) record only a first pass at finding short witnesses. An empty array means the bounded search found none. The Lean proof supplies the additional arguments for 83 and 89 independently and makes no claim to have verified the larger search range.

