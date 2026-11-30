"""Generate a Lean Lucas/Pratt certificate for each integer argument."""
import argparse
from functools import cache
from pathlib import Path

from sympy import factorint, isprime, primitive_root


HEADER = """import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! Kernel-checkable recursive Lucas primality certificates. -/

namespace RowPrimes

private def powFast {p : ℕ} (a : ZMod p) (n : ℕ) : ZMod p :=
  if n = 0 then 1 else
    let x := powFast a (n / 2)
    if n % 2 = 0 then x * x else x * x * a
termination_by n
decreasing_by omega

private theorem powFast_eq_pow {p : ℕ} (a : ZMod p) (n : ℕ) :
    powFast a n = a ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [powFast]
    split <;> rename_i hz
    · simp [hz]
    rw [ih _ (by omega)]
    split <;> rename_i he <;> dsimp only
    · rw [← pow_add, show n / 2 + n / 2 = n by omega]
    · rw [← pow_add, ← pow_succ, show n / 2 + n / 2 + 1 = n by omega]
"""


@cache
def factorization(p):
    return sorted((int(q), int(e)) for q, e in factorint(p - 1).items())


def power_proof(p, root, exponent):
    residue = pow(root, exponent, p)
    lines = [
        f"    have w : ({root} : ZMod {p}) ^ ({exponent} : ℕ) = {residue} := by",
        "      rw [← powFast_eq_pow]",
        "      decide +kernel",
    ]
    return lines, "w"



def certificate(p):
    if p == 2:
        return ["theorem p2 : Nat.Prime 2 := Nat.prime_two"]
    factors = factorization(p)
    root = int(primitive_root(p))
    powers = [f"{q} ^ {e}" for q, e in factors]
    product = powers[-1]
    for power in reversed(powers[:-1]):
        product = f"{power} * ({product})"
    lines = [
        f"theorem p{p} : Nat.Prime {p} := by",
        f"  apply lucas_primality {p} ({root} : ZMod {p})",
    ]
    proof, final = power_proof(p, root, p - 1)
    lines += ["  · " + proof[0].strip(), *proof[1:], f"    exact {final}"]
    lines += [
        "  · intro q hq hd",
        f"    rw [show {p} - 1 = {product} by decide +kernel] at hd",
    ]
    if len(factors) > 1:
        lines += [
            "    simp only [hq.dvd_mul] at hd",
            "    rcases hd with " + " | ".join(f"h{i}" for i in range(len(factors))),
        ]
    for i, (q, _) in enumerate(factors):
        divisor = f"h{i}" if len(factors) > 1 else "hd"
        line = f"have eq := (Nat.dvd_prime_two_le p{q} hq.two_le).mp (hq.dvd_of_dvd_pow {divisor})"
        lines += [f"    · {line}", "      subst q"]
        exponent = (p - 1) // q
        lines += [f"      change ({root} : ZMod {p}) ^ ({exponent} : ℕ) ≠ 1"]
        proof, final = power_proof(p, root, exponent)
        lines.extend("  " + row for row in proof)
        lines += [f"      rw [{final}]", "      decide +kernel"]
    if len(factors) == 1:
        start = next(i for i, line in enumerate(lines) if line.startswith("    · have eq"))
        lines[start] = lines[start].replace("    · ", "    ", 1)
        lines[start + 1:] = [line[2:] for line in lines[start + 1:]]
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primes", nargs="+", type=int)
    args = parser.parse_args()
    primes = set(args.primes)
    for p in sorted(primes):
        if not isprime(p):
            parser.error(f"{p} is not prime")
    pending = list(primes)
    while pending:
        for q, _ in factorization(pending.pop()):
            if q not in primes:
                primes.add(q)
                pending.append(q)
    certificates = ["\n".join(certificate(p)) for p in sorted(primes)]
    Path(__file__).with_suffix(".lean").write_text(
        "\n\n".join([HEADER.rstrip(), *certificates, "end RowPrimes", ""]), encoding="utf-8"
    )


if __name__ == "__main__":
    main()