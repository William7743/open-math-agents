# Stable rank one for finite-kernel group extensions

Let a countable discrete group G map onto Q with finite kernel K. Osin asked whether density of invertibles in the reduced group C*-algebra of Q implies the same for G. The Lean files prove a reduction and the complete invariant-block step. The complementary-block approximation for arbitrary Q remains open. [Original question](https://mathoverflow.net/questions/151774)

The idempotent p averages the left translations by elements of K. It commutes with every left translation and hence with the entire reduced algebra. Pullback U from ℓ²(Q) to ℓ²(G) composes a function with the quotient map. The reverse operator V averages over each fibre. The equalities VU = 1 and UV = p give the continuous multiplicative map a ↦ UaV onto the p-block. A surjective image of a dense set of invertibles supplies the relative invertibles in this block. The chart sends the unit of the quotient algebra to p.

The remaining condition concerns a nontrivial finite kernel and a finite linear combination a of left translations. For every positive tolerance, one needs y close to (1−p)a and z supported in the same corner with yz = zy = 1−p. The formal reduction proves this condition suffices and shows why it is necessary. A theorem about isomorphic groups transfers the small countable models used in the two tests back to arbitrary Lean universes.

## Verify

Use Lean 4.33.1 with the pinned Mathlib and the compiled upstream module `OMAStatements.S_mo_151774` on `LEAN_PATH`. The upstream declaration states the open problem. The kernel audit of each contribution uses only `propext`, `Classical.choice`, and `Quot.sound`. [Pinned upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/3bc901fa14a2f0b16ad917ca4010988d06019ad8/statements/mo-151774.lean)

In Bash, from this directory, run

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o OMAReductions/R_mo_151774_R1.olean OMAReductions/R_mo_151774_R1.lean &&
lean -o InvariantCorner.olean InvariantCorner.lean
```

Flores, Klisse, Ó Cobhthaigh and Pagliero prove stable rank one for reduced twisted group algebras of certain finite-by-group extensions under additional hypotheses. [Research article](https://arxiv.org/abs/2601.19758)
