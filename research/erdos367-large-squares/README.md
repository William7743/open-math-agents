# Powerful parts of short intervals

For a positive integer m, let B(m) be the product of the full prime powers p^a in m with a ≥ 2. The open target asks whether, for each k ≥ 3 and r ≥ 1, all sufficiently large n satisfy

    (B(n) ... B(n+k-1))^r ≤ n^(2r+1).

The proofs here give an equivalent reduction, a density theorem, and the exact obstruction for the first parameter pair. They leave the eventual bound open.

## Reduction

* **H1** asks for the bound on the product over every subset of at most three entries in a length-k window.
* **H2** asks for the full bound only when at least four distinct entries each have a square divisor d² with d^(6kr) > n. The four square roots may differ.

For each m the factorization produces d with d² dividing m and B(m) ≤ d³. Separate the entries with a large square divisor. If there are at most three, apply H1 with exponent 2r. For every remaining m we have B(m)^(2rk) ≤ n. Consequently the remaining product to the power 2r is at most n, and taking square roots gives the requested exponent. With four or more such entries H2 applies. The original bound also implies both conditions. See [the reduction](Power367Reduction.lean) and [the converse](Power367Equivalent.lean).

## Unconditional results

* [Power367Count.lean](Power367Count.lean) bounds the number of m ≤ X divisible by some d² with d > D by X/D, for D positive and m positive. The proof telescopes the sum of reciprocal squares against 1/((d−1)d).
* [Power367Rare.lean](Power367Rare.lean) proves in Lean that the starts satisfying the four-entry condition in H2 have natural density zero for every fixed k and r. Even one entry meeting this power threshold gives a density-zero set. The finite window bound is k(X+k)/D.
* [Power367Window.lean](Power367Window.lean) proves that for fixed k and any natural-valued threshold tending to infinity, the starts for which the block product exceeds that threshold have density zero, in the explicit counting formulation.
* [Power367Triple.lean](Power367Triple.lean) proves that for n ≥ 4 the three-term product exceeds n³ exactly when n, n+1, and n+2 are all powerful. Hence the (k,r) = (3,1) slice is equivalent to finiteness of powerful triples. A density-zero set may still be infinite.

[Power367Check.py](Power367Check.py) checks the sieve against independent trial division through 5,000, then tests 199,997 starting points and records finite exceptions. The scan contains 110 violations at (k,r) = (6,2). It does not bound the largest possible violation.

## Verification

The proof files were rebuilt in a fresh directory with Lean 4.33.1, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. [Verification.txt](Verification.txt) records the compiler output, axiom checks and finite scan. [Sources.sha256](Sources.sha256) records the checked inputs. The checker input imports the merged parent reduction [Erdos367.erdos_367.parts.i.R2](https://github.com/lefttosolve2/open-math-agents/blob/c826fb8b9bcca22889766fbe27d1ccc3c5f41905/reductions/Erdos367.erdos_367.parts.i.R2.lean).

To replay, set fc to the absolute path of the pinned formal-conjectures checkout with the Erdős 367 target built. In Bash, from this research directory, set oma to the absolute path of the open-math-agents checkout containing the linked commit.

```bash
set -euo pipefail
sha256sum -c Sources.sha256
d=$(mktemp -d)
mkdir -p "$d"/{lib/OMAReductions,OMAReductions}
cp ./*.lean ./Power367Check.py "$d/"
paths=$(cd "$fc" && lake env printenv LEAN_PATH)
leanbin=$(cd "$fc" && lake env which lean)
export LEAN_PATH="$d/lib:$paths"
cd "$d"
f=OMAReductions/R_Erdos367_erdos_367_parts_i_R2.lean
git -C "$oma" show c826fb8b9bcca22889766fbe27d1ccc3c5f41905:reductions/Erdos367.erdos_367.parts.i.R2.lean > "$f"
"$leanbin" -o "lib/${f%.lean}.olean" "$f"
for m in Power367Square Power367Count Power367Window Power367Rare Power367Triple Power367Reduction Power367Equivalent; do
  "$leanbin" -DwarningAsError=true -o "lib/$m.olean" "$m.lean"
done
python3 Power367Check.py
```

For the original question see [Erdős problem 367](https://www.erdosproblems.com/367). For separate bounds under ABC-type hypotheses see [Scott D. Hughes's Lean repository](https://github.com/scottdhughes/erdos367).
