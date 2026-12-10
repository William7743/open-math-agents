# A degree-seven descent for the 28-vertex Ramsey bound

The reduction in [receipt 77195](https://lefttosolve.com/r/77195) concerns the upper bound R(3,8) ≤ 28, a hypothesis in the existing 35-vertex regularity proof. For a vertex v, its score counts the other vertices that share exactly one neighbor with it.

A triangle-free counterexample on 28 vertices with independence number at most seven can be extended on the same vertex set to a maximal triangle-free graph. Its maximum degree is at most seven because every neighborhood is independent. If the maximum degree were d ≤ 6, the handshake lemma would give at most 14d edges, and deleting a vertex of degree d would leave at most 13d ≤ 78 edges. Thus the first hypothesis, a lower bound of 79 edges on 27 vertices, forces a degree-seven vertex.

Choose a degree-seven root of minimum score. Delete that root. Its seven neighbors form an independent set A of vertices of residual degree at most six. Every other residual vertex has a neighbor in A. Both endpoints of every residual nonedge with no common neighbor lie in A. These last two constraints follow from maximal triangle-freeness. The second hypothesis says that each such extension, requiring the absence of an independent eight-set only in the deletion, has a degree-seven vertex of strictly smaller score. That contradicts the choice of the root. The reduction and the 99 finite score certificates are kernel-checked.

## Catalogue observations

The input is the [27-vertex Ramsey graph6 catalogue](https://users.cecs.anu.edu.au/~bdm/data/r38_27.g6.gz). The [classification paper](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v19i4p36) gives the enumeration. Its compressed SHA-256 is `9a2e9723342872c95327c5bc194f5d22764b87f079047bcffcba359abf5cc7b5`.

| Filter | Source graphs | Marked choices |
| --- | ---: | ---: |
| Catalogue | 477,142 | |
| Independent seven-set of vertices of degree at most six | 4,713 | 8,287 |
| One-vertex extension is maximal triangle-free | 95 | 99 |
| Root minimizes the score among degree-seven vertices | 0 | 0 |

The surviving 99 markings consist of 44 choices on 90-edge graphs and 55 on 91-edge graphs. Each certificate names the input line, the marked seven-set, and another degree-seven vertex whose score is strictly smaller. The score drops by one in 6 cases, two in 32, three in 37 and four in 24. A separate run tested all 477,142 input graphs for triangles and independent eight-sets, with positive controls for both rejections. The minimum edge count over the input file is 85, attained by four graphs.

The 99 individual score comparisons have Lean proofs. The general descent hypothesis still needs a kernel proof that all eligible marked deletions are covered, or a direct mathematical proof. Scanning the published data checks all input records. Proving the input complete up to isomorphism and proving the marking filter exhaustive in Lean remain separate obligations.

## Reproduction

With Python 3.10 or later, NetworkX and a C++20 compiler, save the compressed input as `r38_27.g6.gz` in this directory and run:

```sh
c++ -std=c++20 -O3 extension_scan.cpp -o extension_scan.exe
python validate_catalogue.py
python extension_scan.py
python extension_scan.roots.py
python generate_catalogue99.py
```

`extension_scan.json` contains counts by edge number. The two witness JSON files record disjoint independent seven-sets and strict score improvements. The scoring script reads the candidate file anew with NetworkX. The Lean generator checks the compressed input digest and the correspondence of all 99 source rows and marked sets. From the pinned formal-conjectures environment (commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1), place the Lean modules in one directory, include that directory on `LEAN_PATH`, and compile `Catalogue99.lean`, `RootScore.lean`, then `Catalogue99Bridge.lean`. The last identifies the executable score with its graph-isomorphism-invariant cardinality definition.

The 35-vertex argument motivating this search is already in [the upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/cf01a3d665d6dc3209120c5681638d40dc83bb86/reductions/RamseyNumbers.ramsey_number_three_nine.R1.H2.R1.lean). Its published source is [Goedgebeur and Radziszowski, Theorem 3](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i1p30). The present reduction addresses the 28-vertex hypothesis of that argument.


## Verified lower bound and coverage theorem

Order27Bound.lean proves that 27-vertex graphs of the required type have at least 80 edges, which supplies the required bound of 79. The proof uses the previously merged [small-order edge certificates](https://github.com/lefttosolve2/open-math-agents/blob/cbca7557de8ea4239ee3de83b0393f888fadec57/proofs/RamseyNumbers.ramsey_number_three_nine.R2.H1.lean). Their original authors and the neighborhood-counting sources are credited in the file. The short additional calculation sums the local deficiency estimates to obtain 1,188 + 12e ≤ 27e.

Run generate_coverage99.py after generating the score certificates to reproduce Coverage99.lean. This module transfers all 99 strict inequalities through root-preserving isomorphisms. With the submitted reduction staged under its OMAReductions module name, compile Order27Bound.lean, Coverage99.lean, CensusToDescent.lean and CensusOnly.lean. The last theorem states the 28-vertex Ramsey upper bound assuming only CensusCovers. That premise asks for a root-preserving isomorphism to an explicit table entry for every eligible marked graph. Its proof remains open.
