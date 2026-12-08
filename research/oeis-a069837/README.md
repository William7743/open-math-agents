# Decimal words avoiding any fixed finite prime sieve

For each positive modulus m coprime to 10, every residue modulo m occurs at every digit length n greater than (m−1)φ(m), among decimal numbers made of just 2 and 3 with final digit 3. Given any fixed finite set of primes, numbers of every sufficiently large length in this alphabet can therefore avoid every prime divisor in the set.

Start with all digits 2 except the final 3. Replacing 2 by 3 in a position divisible by φ(m) adds 1 modulo m by Euler's theorem. Fewer than m changes attain any desired residue. To avoid the given primes other than 2 and 5, use residue 1 modulo their product. The final digit already excludes 2 and 5.

This establishes a local property relevant to [OEIS A069837](https://oeis.org/A069837). Primality with the allowed digits at every length above 128 remains open in this argument.

Lean 4.33.1, with the project's pinned Mathlib. Build the modules in the order DigitBlocks, Residues, FiniteSieve. The final theorems are `DigitBlocks.exists_residue` and `DigitBlocks.avoids_finite_primes`.
