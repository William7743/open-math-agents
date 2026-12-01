# Tournament feedback arc set in the OMA Turing-machine model

For each fixed vertex cap `N`, there exists a single deterministic Mathlib TM2 machine that handles every input up to that cap and every positive rational tolerance. It returns the encoding of an **exact optimal ranking** and takes at most the length of the encoded input in the TM2 transition model. `PTASBounded.bounded_main` proves the approximation and machine clauses of the OMA statement with the additional hypothesis `x.1 ≤ N`.

The machine depends on the cap. Its finite program contains a lookup table of optimal rankings and can grow enormously with `N`. Mathlib counts an entire finite straight-line statement tree as one transition. The construction gives neither a single PTAS machine for unbounded inputs nor a practical algorithm for large tables. Optimal rankings in this bounded construction are selected by finite minimization and classical choice.

## Uniform local search

`PTASLocal.locRank` is a separate, executable method with no cap. It starts from vertices sorted by indegree (ties by vertex index), tests every single-vertex relocation and takes the first strictly cheaper ranking. The list of candidates has length `n*n`. Its completeness proof identifies relocations with all permutations preserving the relative order of every other vertex. Each accepted move decreases the natural-valued cost. The sum of final cost and successful moves is bounded by the starting cost, which is at most `n*n`.

`PTASLocal.rank_spec` proves local optimality and the indegree-order conditions on the actual OMA input and ranking types. `PTASIntegration.h1_of_runs` connects these facts to H1 of [the proposed Mathieu–Schudy reduction](https://github.com/lefttosolve2/open-math-agents/pull/164195). Its one remaining premise is a uniform polynomial-time TM2 implementation of the computed ranking. The paper gives the derandomized approximation scheme and the formal reduction is due to its PR author. [Mathieu and Schudy, *How to Rank with Fewer Errors*](https://cs.brown.edu/people/wschudy/papers/fast_journal.pdf)

A five-vertex tournament shows why local search alone cannot finish the scheme. Orient all edges toward the smaller vertex except for `0 → 3`. The locally optimized ranking has cost 2, and the reverse-index ranking has cost 1. The kernel checks the failure of the approximation inequality at tolerance 1/2 in `PTASExample.local_gap`. Running the executable method on all 1,024 labeled tournaments of order five gives the move-count histogram 362, 436, 205, 20, 1 for zero through four successful moves; final costs sum to 1,410.

## Files

| File | Result |
| --- | --- |
| PTASDegree, PTASMoves, PTASDescent, PTASLocal | Computable ranking, complete move generator, descent and the local optimum specification |
| PTASExample, PTASCheck | Kernel-checked counterexample and exhaustive five-vertex execution |
| PTASHeader, PTASTable | Two-field scanner with a verified continuation, and a single-stack finite dictionary dispatcher |
| PTASFinite, PTASBounded | Injective tournament encoding, finite optimal dictionary and the bounded TM2 theorem |
| PTASIntegration | Implication into the pinned proposed H1 |
| Verification.txt | Clean build, axiom checks and computation results |

## Reproduce

Use Lean 4.33.1 and a [FormalConjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with its pinned Mathlib cache. Obtain the [original OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/a32726d7f97ded2c1798a20714457952adf65071/statements/opg-ptas-for-feedback-arc-set-in-tournaments.lean) and the [exact proposed R1 source](https://github.com/lefttosolve2/open-math-agents/blob/cd5137adb527f566af53f0f38a92c8bdf50ca0d7/reductions/opg-ptas-for-feedback-arc-set-in-tournaments.R1.lean). The script checks both input blob hashes, builds them from source and compiles each new module with warnings as errors. The OMA statement contains its original open theorem; the audits of our results list only the standard proof axioms.

```sh
bash replay.sh /path/to/formal-conjectures /path/to/statement.lean /path/to/reduction.R1.lean /tmp/new-ptas-replay
```
