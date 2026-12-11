# Binary Legendre pairs for residual Hadamard orders

[Submission receipt](https://lefttosolve.com/r/81138) · [Parent step](https://lefttosolve.com/p/Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2) · [Lean source](../../reductions/Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.lean)

The unconditional theorems `order_156`, `order_172` and `order_188` certify three published examples in Lean. The general Hadamard conjecture remains open. The contribution here is the formalization of the construction and the reduction of the remaining branch to a restricted binary Legendre pair problem.

## Construction and remaining question

For two sign sequences of length n with sums 1, assume the sum of their cyclic autocorrelations is −2 at each nonzero shift. In each half, use one border position followed by n residues. The two kinds of interior columns at index j are

* (1, a(i+j), 1, b(i+j))
* (1, b(j−i), −1, −a(j−i))

Each sequence expression ranges over all i modulo n. The two border columns have constant blocks (−1, +1, −1, +1) and (−1, +1, +1, −1). Within a half, the two border entries cancel the correlation sum. Across halves, reflecting i to k−j−i cancels the mixed sums. The theorem `legendre_construction` proves H1 for arbitrary positive n.

For odd k in the parent problem, `small_orders` handles all k ≤ 47 after the parent's exclusions. H2 asks for such sequences of length 2k−1 at the remaining k > 47. This sufficient condition could be stronger than the original matrix existence problem.

## Certificates and sources

Each matrix is stored by rows with + and − encoded as ASCII signs. The source data in [pairs.json](pairs.json) record the normalization for each paper. Bit i in the corresponding Lean numeral is 1 exactly at a positive entry.

| Length | Matrix | Published sequence |
| --- | --- | --- |
| 77 | [156 × 156](H156.txt) | [Turner, Kotsireas, Bulutoglu and Geyer, Table 1](https://arxiv.org/pdf/2101.10918#page=16) |
| 85 | [172 × 172](H172.txt) | [Kotsireas, Koutschan, Bulutoglu and Turner, first blocks in §4](https://www.ricam.oeaw.ac.at/files/reports/22/rep22-05.pdf#page=9) |
| 93 | [188 × 188](H188.txt) | [Balonin and Đoković, v = 93](https://arxiv.org/pdf/2010.02829#page=3) |

Run `python check_pairs.py` in this directory to regenerate the three text files, check every nonzero shift, and verify every column inner product with integer arithmetic. The [cross-check log](pairs-verified.txt) gives the exact Lean numerals and the number of distinct column pairs. Lean independently checks the signs, sums and shifts via kernel reduction.

The project checker used Lean 4.33.1 and upstream revision `7d7cf3cae7b211816df712a7faf342af7cfb3885`. See the [input hashes](checker-input.json), [verdict](verdict.json) and [axiom report for all eleven theorems](audit-axioms.txt).

