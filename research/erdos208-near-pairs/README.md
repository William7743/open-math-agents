# Large square divisors and near pairs in logarithmic intervals

[Site receipt](https://lefttosolve.com/r/80381) · [Lean proof](../../reductions/Erdos208.erdos_208.variants.log_bound.R3.H2.R1.lean) · [Checker verdict](verdict.json) · [Axiom audit](audit-axioms.txt)

This is a conditional reduction of [@MBimrose's large-square step](https://github.com/lefttosolve2/open-math-agents/pull/232783) for the logarithmic gap variant of [Erdős problem 208](https://www.erdosproblems.com/208). Codex prepared the Lean code and finite computation for William7743. The uniform estimates are open.

## What holds unconditionally

Write L = ⌈log₂ x⌉ for positive x. A hit is a number in (x,x+8L] divisible by the square of a prime greater than L. Count each number only once. For N ≥ 2³² the number of starting points x in [0,N) with at least 1.691 L hits is bounded by

**39 N / ⌈log₂ N⌉.**

The [finite bound](../../reductions/Erdos208.erdos_208.variants.log_bound.R3.H2.R1.lean#L498) and [density-zero statement](../../reductions/Erdos208.erdos_208.variants.log_bound.R3.H2.R1.lean#L526) allow L to vary with x. To see why the proportion shrinks, split off x ≤ 2^⌊K/2⌋, where K = ⌈log₂ N⌉. For the other starts, use a common divisor cutoff ⌊K/2⌋+1 and a common window length 8K. Count each hit in at most 8K windows. A telescoping sum bounds the total number of integers hit even when the possible square roots include composite numbers.

Separating the prime 2 from the odd candidates also bounds the number covered by small prime squares by 5 L when L ≥ 2. Hence the starts with **at most 1.309 L squarefree integers** in their window [have natural density zero](../../reductions/Erdos208.erdos_208.variants.log_bound.R3.H2.R1.lean#L644). A density-zero set can still be infinite. These results alone do not settle the gap question.

## What would give the pointwise bound

Round x down to a multiple X of L and put Y = X + 9L. Consider pairs of hits u < v in (X,Y] at distance at most seven. Write u = a p² and v = b q².

1. When (pq)² ≤ Y, both primes are at most ⌊√Y/(L+1)⌋. Compute the left endpoint as X + p² − (X mod p²).
2. Otherwise ab < Y. Reconstruct p from a as ⌊√⌊X/a⌋⌋ + 1 and similarly for q. This works because successive values a p² are too far apart for two to occur in the padded window.

The [two hypotheses](../../reductions/Erdos208.erdos_208.variants.log_bound.R3.H2.R1.lean#L691) bound the number of distinct left endpoints in each family by L/3 at all sufficiently large scales on the aligned grid. Only the last hit of each eight-position block can lack a nearby successor. Thus the original window has at most L + 2 L/3 hits and at least 4 L/3 squarefree values under these estimates. Neither estimate is used in the unconditional results above.

## Reproduction

The parent commit pins the upstream reduction and checker. Lean 4.33.1 accepted the [exact file](checker-input.json). All 33 theorems were also audited separately.

Compile the [finite experiment](sample34.cpp) from this directory with a C++17 compiler.

```sh
g++ -std=c++17 -O3 -DNDEBUG -Wall -Wextra sample34.cpp -o sample34
./sample34
```

For L from 14 through 24 the program checks multiples X of L satisfying max(2^(L−2), 25 L²) ≤ X ≤ 2^L. It independently sieves prime-square multiples, verifies the reconstructions and tests every translated window with X ≤ x < X+L. The extra size restriction affects only the smallest tested scales. The [output](sample34.log) covers 1,097,971 aligned starts and 25,152,773 translated windows counted across scales. The largest two endpoint counts were 3 and 4, and the largest hit count was 9. No finite computation enters the Lean proof.

