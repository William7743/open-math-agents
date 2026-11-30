"""Generate a Lean certificate for the fixed-r=5 interval. Uses Python's standard library."""
from math import isqrt
from pathlib import Path


def nat_literal(value):
    width = value.bit_length()
    if width <= 2048:
        return hex(value)
    shift = width // 2
    return f"(({nat_literal(value >> shift)} <<< {shift}) + {nat_literal(value % (1 << shift))})"


N = 1_000_000
flags = bytearray([1]) * (N + 1)
flags[:2] = bytes(2)
for d in range(2, isqrt(N) + 1):
    if flags[d]:
        flags[d*d::d] = bytes((N-d*d)//d + 1)

packed = bytearray((N + 8) // 8)
for x, prime in enumerate(flags):
    if prime:
        packed[x // 8] |= 1 << (x % 8)

candidates = [s for s in range(7, 2238, 2) if flags[s] and flags[2*s+9]]
used = set()
for n in range(428, N+1, 2):
    used.add(next(s for s in candidates if 5*s < n and flags[n-s-4]))

head = f"""import SunMaskPrime
import SunMaskCover

namespace SunMillion

private def P : ℕ := {nat_literal(int.from_bytes(packed, "little"))}
private def candidates : List ℕ := {sorted(used)}

local instance fastPrime (x : ℕ) : Decidable x.Prime := Nat.decidablePrime' x
"""
tail = Path("SunMaskTail.lean.in").read_text(encoding="utf-8")
Path("SunMillion.lean").write_bytes((head + tail).encode("utf-8"))

