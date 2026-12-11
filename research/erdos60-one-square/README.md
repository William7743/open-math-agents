# Four-cycles after adding a vertex

[Lean file](OneSquare.lean) · [axioms](audit-axioms.txt) · [source hashes](verified58.json) · [finite checks](polarity58.json)

This is a partial result for the [two-copy version of Erdős 60](https://lefttosolve.com/p/Erdos60.erdos_60.variants.two_copies). The statement quantifies over all sufficiently large orders. The conditional theorem at the end of the file still needs an unbounded family with an extremal upper bound.

## What was checked in Lean

Let C(G) count subgraphs isomorphic to a four-cycle, including cycles with chords. For any graph G, add one vertex with neighborhood S. The number of additional cycles is

$$\sum_{z\in V(G)} \binom{|N_G(z)\cap S|}{2}.$$

Each new cycle has a unique vertex z opposite the new vertex. The Lean proof of [copy_gain](OneSquare.lean#L156) uses the equivalent double count by opposite pairs.

Now suppose G has no four-cycle. Take a vertex u and a subset T of its neighbors. The new vertex joins u and all of T. The edge gain is |T| + 1, and [split_count](OneSquare.lean#L198) gives the exact number of cycles

$$\binom{|T|}{2}+\sum_{x\in T}|N_G(u)\cap N_G(x)|.$$

The second term counts the edges from u to T that lie in a triangle. It explains why one must check the triangle condition before concluding that a two-element T creates just one square.

## Consequences for the two-copy question

Write ex(m) for the maximum number of edges in an m-vertex graph with no four-cycle. Suppose the two-copy statement holds at m + 1. In each m-vertex extremizer,

* any edge gives ex(m + 1) ≥ ex(m) + 2 by choosing one neighbor,
* two incident edges that lie in no triangle give ex(m + 1) ≥ ex(m) + 3.

Consequently, if the increment is at most two, all edges outside triangles form a matching. See [matching](OneSquare.lean#L294). The [conditional disproof criterion](OneSquare.lean#L309) uses the actual formal-conjectures statement and would need arbitrarily large m with a square-free graph G, two such incident edges, and ex(m + 1) ≤ e(G) + 2.

## Finite examples and scope

Run `python polarity58.py` with Python 3. The script constructs the orthogonality graph of projective points over each field of order 2, 4, 8, 16 and 32. At an absolute point it tests one choice for every size of T from zero through q, 67 tests in all. It independently counts four-cycles by all unordered pairs of opposite vertices. For |T| = 2 the triples (vertices, edges, cycles) are (8, 12, 1), (22, 53, 1), (74, 327, 1), (274, 2315, 1) and (1058, 17427, 1). These Python tests do not compute ex(m + 1).

For polarity orders m = q² + q + 1 and E = q(q + 1)²/2, this construction gives E + 3 edges and one square. An upper bound ex(m + 1) ≤ E + 2 for arbitrarily large eligible q would suffice. The finite-field construction and this extremal upper bound are outside the Lean result here.

## Sources and reproduction

The special construction comes from [He, Ma and Yang, Section 10](https://arxiv.org/abs/1912.00986) and [Howe, Huffman, Kohlmeyer and Kruer, Lemma 2.1](https://hexagonmath.org/pdf/2611.00751v1). The Lean file imports [@i-qedaudit's R4](../../reductions/Erdos60.erdos_60.variants.two_copies.R4.lean) from [receipt 36003](https://lefttosolve.com/r/36003), using its codegree and automorphism identities and following its conversion between subgraph conventions.

Checked in Lean 4.33.1 with formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Stage the linked R4 file as `OMAReductions/R_Erdos60_erdos_60_variants_two_copies_R4.lean` in that environment and build its module before checking OneSquare.lean. All 20 theorem declarations were audited. Developed with Codex for William7743.

