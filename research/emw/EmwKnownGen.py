"""Generate the two Lean witnesses used by EmwKnown.lean (requires gmpy2)."""
import hashlib
from array import array
from math import isqrt
from pathlib import Path

from gmpy2 import mpz


def pell_point(d, expected_period):
    root = isqrt(d)
    offset, denominator, quotient = 0, 1, root
    terms = array("I", [root])
    while True:
        offset = denominator * quotient - offset
        denominator = (d - offset * offset) // denominator
        quotient = (root + offset) // denominator
        if denominator == 1:
            break
        terms.append(quotient)
    assert len(terms) == expected_period

    # Product of [[a,1],[1,0]] over the continued-fraction quotients.
    def product(lo, hi):
        if hi - lo < 128:
            u, v, w, z = mpz(1), mpz(0), mpz(0), mpz(1)
            for j in range(lo, hi):
                a = terms[j]
                u, v, w, z = a*u+v, u, a*w+z, w
            return u, v, w, z
        mid = (lo + hi) // 2
        a, b, c, e = product(lo, mid)
        u, v, w, z = product(mid, hi)
        return a*u+b*w, a*v+b*z, c*u+e*w, c*v+e*z

    x, _, y, _ = product(0, len(terms))
    assert x*x - d*y*y == 1
    return x, y


def shift_tree(value, width):
    if width <= 8192:
        return "0x" + format(value, "x")
    half = 4 * ((width // 2) // 4)
    high = value >> half
    low = value - (high << half)
    return f"(Nat.shiftLeft {shift_tree(high, width-half)} {half} + {shift_tree(low, half)})"


def emit(module, d, period, residues):
    x, y = pell_point(d, period)
    declarations = []
    audits = []
    for name, value, modulus, expected in residues:
        assert (x if value == "x" else y) % modulus == expected
        declarations.append(f"theorem {name} : {value} % {modulus} = {expected} := by decide +kernel")
        audits.append(f"#print axioms {name}")
    source = f"""import Mathlib.NumberTheory.Pell
set_option maxRecDepth 4096
set_option maxHeartbeats 0
namespace {module}

def x : ℕ := {shift_tree(x,x.bit_length())}
def y : ℕ := {shift_tree(y,y.bit_length())}

theorem norm : x*x = 1 + {d}*y*y := by decide +kernel
""" + "\n".join(declarations + ["#print axioms norm"] + audits) + f"\nend {module}\n"
    path = Path(f"{module}Generated.lean")
    data = source.encode("utf-8")
    path.write_bytes(data)
    print(f"{path} {len(data)} bytes SHA-256 {hashlib.sha256(data).hexdigest()}")


if __name__ == "__main__":
    emit("EmwGiant", 39028039587479, 3650856, [("x_mod", "x", 25, 20)])
    emit("EmwDyadic", 117477414815, 22346,
         [("x_mod", "x", 4, 1), ("y_mod", "y", 8, 4)])
