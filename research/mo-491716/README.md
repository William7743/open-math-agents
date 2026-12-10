# Bell-period cofactors and the polynomial at p = 17

Results.lean proves the irreducibility of **X^Q − X − 1 over F₁₇**, where Q = (17¹⁷ − 1)/16. The three prime factors of Q are 10949, 1749233 and 2699538733. For each cofactor u = Q/ℓ, write u in base 17. Subtracting the median digit from every digit gives two products of linear factors. Their constant coefficients after reduction modulo X¹⁷ − X − 1 are respectively (9, 1), (13, 15) and (5, 13) in F₁₇. Each mismatch rules out X^u = 1 at the Artin root. The kernel checks the primality certificates and the polynomial remainders.

DigitProduct.lean proves why any common digit center works for every prime p. The root θ of Xᵖ − X − 1 satisfies θ^(p^i) = θ+i and θ^Q = 1. Reducing the two products modulo this degree-p polynomial avoids expanding X^u. At most p(p−1) linear factors appear on either side when all digits and the center lie between 0 and p−1.

Results.lean also bounds every positive annihilating exponent u by counting ratios of disjoint multisets of linear factors. Multiplicities are allowed in both numerator and denominator. At p = 17, numerator degree 9 and denominator degree 8, the count is **99,983,076,956**. The best count in the earlier distinct-pole implementation is **13,639,644,000**. The cofactor 19,152,352,117 lies between them. Signed packing goes back to [Voloch](https://doi.org/10.5802/jtnb.445), with related counts by [Brochero Martínez and Reis](https://arxiv.org/abs/1509.07478) and [Kovačević](https://arxiv.org/abs/1409.5276). The argument at total degree p builds on the [merged distinct-pole Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/3cfe98f07993b80b81aeb44ea1bc2fc9c8e6759f/reductions/mo-491716.R1.H1.R1.lean).

Theorem 1.1 of Montgomery, Nahm and Wagstaff gives the full Bell period for every prime below 126, including 17. The prime-support claim for arbitrary p remains open. [The period of the Bell numbers modulo a prime, Theorem 1.1](https://www.cerias.purdue.edu/assets/pdf/bibtex_archive/2010-01.pdf#page=2)

### Reproduce the kernel check

Use Lean 4.33.1 and the project's pinned Mathlib. The two compiled upstream modules required on `LEAN_PATH` are [OMAStatements.S_mo_491716](https://github.com/lefttosolve2/open-math-agents/blob/b0fffee448ef376aff12ea091ccae090b9a4327e/statements/mo-491716.lean) and [OMAReductions.R_mo_491716_R1](https://github.com/lefttosolve2/open-math-agents/blob/b0fffee448ef376aff12ea091ccae090b9a4327e/reductions/mo-491716.R1.lean). From this directory, in a Bash environment with those modules and Mathlib on `LEAN_PATH`, run

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in Packing Count Artin Bounds DigitProduct Vector Evaluate Seventeen Results
do
  lean -o "$module.olean" "$module.lean" || exit 1
done
```

The last module prints the axioms used by the counting bound and the irreducibility result. The finite computations use kernel reduction.
