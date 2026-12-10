# Finite rooted pieces in Seymour's self-minor conjecture

This directory addresses the finite-separator step `opg-seymours-self-minor-conjecture.R4.H1` in the LeftToSolve project. The conjecture about all countably infinite graphs remains open. [Upstream reduction R4](https://github.com/lefttosolve2/open-math-agents/blob/e5b0424b57174f10ab04bb33c874d2c00316b54e/reductions/opg-seymours-self-minor-conjecture.R4.lean)

**Published input.** Robertson and Seymour's Theorem 1.7 applies to a sequence of finite graphs with vertex and edge labels in a well-quasi-order. For finite vertex colours, use equality as the order, give all edges one common label, and orient each edge arbitrarily. After forgetting directions, the resulting branch sets are disjoint and connected. Each contains a vertex of the required colour, and each source edge has a corresponding edge between the branch sets. This gives the hypothesis of `rooted_of_wqo`. [Graph Minors XXIII, Theorem 1.7](https://web.math.princeton.edu/~pds/papers/GM23/GM23.pdf#page=6)

**Checked implication.** In the sequence of induced graphs on the separator together with each finite piece, assign one distinct colour per separator vertex and one further colour elsewhere. The branch for a root must contain that root, the unique vertex of its colour. Disjointness then prevents any other branch from using it. Every remaining vertex used by a branch lies in the target piece. These are the exact root and landing conditions in the upstream step. Lean takes the finite-colour consequence of Theorem 1.7 as an explicit hypothesis. [Root.lean](Root.lean) · [Label and minor definitions](Labels.lean)

**Additional checked lemmas.** Models compose by taking unions of branch sets. Higman's lemma matches the lists of connected components in two graphs and the matched models give a model on their union. Bounded-order sequences repeat a labelled graph, and unbounded orders admit a strictly increasing subsequence. [Composition](Trans.lean) · [Component assembly](Union.lean) · [Size lemmas](Bounds.lean)

The two upstream modules are included at the pinned revision for use with Lean 4.33.1 and its Mathlib environment. `Root.lean` uses the upstream definitions. Its axiom audit lists `propext`, `Classical.choice` and `Quot.sound`. The published graph-minor theorem is an external mathematical input.

