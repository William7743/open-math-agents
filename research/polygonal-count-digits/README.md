# Prime powers among square–pentagonal–hexagonal representation counts

For nonnegative indices, let `a(n)` count the ordered triples satisfying `x² + y(3y−1)/2 + z(2z−1) = n`. The assigned problem asks whether every positive power of every prime occurs as an exact value of `a`. See [A160324](https://oeis.org/A160324) and the [published witness indices in A165141](https://oeis.org/A165141/b165141.txt).

## The digit formula

Take a box of side `L = 2^s` and radix `b = 2^(2s+1)`. Form three integers by summing `b^v` over the first `L` square, pentagonal and hexagonal values, respectively. Their product collects triples by the sum of their three exponents. For a fixed sum, fixing the last two indices leaves at most one possible square index. Every coefficient is therefore at most `L² < b` and multiplication produces the coefficients as digits without carries. At every index `n < (L−1)²`, the box contains all representations of `n`. The digit there equals `a(n)`.

- [Radix.lean](Radix.lean), [Packed.lean](Packed.lean), [Box.lean](Box.lean) and [Digits.lean](Digits.lean) prove the digit and truncation formulas.
- [Certificate.lean](Certificate.lean) checks the published witnesses for multiplicities 1 through 128 using a single box of side 256. The closed arithmetic proof uses `decide +kernel`. [Small.lean](Small.lean) translates the digits back to the original count.
- [Criterion.lean](Criterion.lean) gives the forward reduction. [Equivalent.lean](Equivalent.lean) proves that coverage of prime powers above 128 by the stable digits is equivalent to the assigned conjecture. Coverage above 128 remains open in general.
- The [upstream reduction](reductions/OeisA160324.conjecture3.R1.H2.R1.H1.R1.lean) is self-contained relative to its parent. The [finite child proof](waiting/proofs/OeisA160324.conjecture3.R1.H2.R1.H1.R1.H1.lean) imports that reduction directly.

## Unbounded counts in residue classes

For every positive modulus and every residue attained by a represented number, the representation counts are unbounded among numbers in that residue. To see this, shift each of the three indices by multiples of twice the modulus. A box of side B gives B³ different triples in the same residue and only O(B²) possible sums. One sum must have many representations. [LargeClass.lean](LargeClass.lean) proves this pigeonhole argument for the original count. Which exact multiplicities occur remains open.

## Numerical witness beyond the published table

At `n = 27,849,866`, the count is `5,041 = 71²`. An FFT suggested candidate indices. Exact integer counting checked the witness, and a second enumeration using integer square roots confirmed it. The index is a witness with no minimality claim. This case has a Python check. The Lean finite-range theorem above covers 1 through 128.

Run `python A160324Witness.py verify A160324Witness5041.json` to check the numerical witness. Install NumPy for the large-witness verifier and FFT search. The [prefix results](A160324Witnesses.json) include a separate numerical check of multiplicities through 256.

## Lean environment

Use Lean 4.33.1 with [Formal Conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) and the parent reductions from [open-math-agents at 5ee1f56](https://github.com/lefttosolve2/open-math-agents/tree/5ee1f56ac096d8d850c4d5a8e66de29118a92d39). Stage the parents as `OMAReductions.R_OeisA160324_conjecture3_R1` and `OMAReductions.R_OeisA160324_conjecture3_R1_H2_R1`, using the project's checker. With the archive directory and those compiled modules on the Lean search path, compile Radix, Packed, Box, Digits, Certificate, Small, Criterion and Equivalent in that order with `lake env lean -o <name>.olean <name>.lean`.

