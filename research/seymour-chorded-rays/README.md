# A clique minor when every ray has a chord

[Site receipt](https://lefttosolve.com/r/80407) · [Lean proof](../../proofs/opg-seymours-self-minor-conjecture.R2.H2.R1.H2.lean) · [Project verdict](verdict.json) · [Axiom audit](audit-axioms.txt)

This proves [the separated-chord step R2.H2.R1.H2](https://lefttosolve.com/p/opg-seymours-self-minor-conjecture.R2.H2.R1.H2) of the countable version of Seymour's self-minor conjecture. Codex prepared the proof for William7743.

## Stronger statement proved here

Suppose a graph has a ray and every ray has at least one chord, an edge joining two nonconsecutive vertices of the ray. Then the graph has a countably infinite clique minor. If the vertex set is countable, it follows that the graph admits a self-minor model omitting a vertex.

This proof needs no connectedness assumption on the ambient graph and no condition on ascending chains after finite vertex deletion. Only one chord per ray is required. The case where the graph has an induced ray is outside this argument.

## Proof

1. Fix a ray r. Call an index i a hub if r(i) has neighbours arbitrarily far along r. If the hub indices were bounded, start beyond them and repeatedly jump to the last neighbour on the original ray. Each jump goes forward by at least one. A chord in this new ray would contradict the choice of the last neighbour at its earlier endpoint.
2. Choose a hub as the start of the first block. At each stage, choose the next hub beyond a neighbour of every previous hub used as a block start. There are only finitely many such requests at each stage. Each block consists of the vertices from its start up to but excluding the next start.
3. These blocks are disjoint and connected. Each later block contains a neighbour of the starting vertex of every earlier block. Thus every pair of blocks is joined by an edge.
4. Inject the original vertices into the positive block indices. Assign each vertex its corresponding block. Every edge is realized, and the first vertex in block zero is unused. The model is therefore proper.

The proof reuses the [parent reduction's connected_interval lemma](../../reductions/opg-seymours-self-minor-conjecture.R2.H2.R1.lean#L220). The project checker verified the [exact file](checker-input.json) with Lean 4.33.1. The five declarations, including `OMA.solution`, were separately checked for axiom dependencies.

