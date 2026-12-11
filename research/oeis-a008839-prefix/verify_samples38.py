"""Finite decimal suffix checks only. Run with an optional path to the Lean source."""
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
DEFAULT = HERE / "reductions" / "oeis-a008839.R1.lean"
RESIDUES = (2, 3, 17, 18, 25, 26, 27, 30, 33, 41, 42, 43, 46, 47, 50, 51, 57, 58,
            62, 63, 65, 66, 67, 75, 82, 89, 90, 91, 95, 97, 98, 99, 105, 106, 107,
            110, 111, 113, 115, 121, 122, 123, 126, 127, 131, 145, 146, 147, 153,
            154, 155, 159, 163, 170, 171, 175, 177, 185, 186, 187, 191, 193, 194,
            195, 203, 209, 210, 211, 217, 218, 219, 222, 223, 225, 226, 227, 233)


def read_h1(path):
    if path is None:
        return set(RESIDUES)
    match = re.search(r"def H1 : Prop :=[^{}]*?k % 1024\s*∈\s*\(\{([\d,\s]+)\}",
                      path.read_text(encoding="utf-8"))
    if not match or tuple(map(int, match[1].split(","))) != RESIDUES:
        raise ValueError("Source H1 differs from the embedded list or has unexpected syntax")
    return set(RESIDUES)


def first_zero(k):
    # 25 > 10 ensures that all k//2 positions are genuine digits.
    width = k // 2
    n = min(width, 100)
    while True:
        tail = pow(5, k, 10**n)
        for pos in range(n):
            tail, digit = divmod(tail, 10)
            if digit == 0:
                return pos
        if n == width:
            return None
        n = min(width, 2*n)


def check(end, residues=None):
    count, largest, witnesses, missing = 0, -1, [], []
    for k in range(59, end + 1):
        if residues is not None and k % 1024 not in residues:
            continue
        count += 1
        pos = first_zero(k)
        if pos is None:
            missing.append(k)
        elif pos > largest:
            largest, witnesses = pos, [k]
        elif pos == largest:
            witnesses.append(k)
    return dict(inclusive_range=[59, end], checked=count, max_first_zero=largest,
                maximizers=witnesses, no_zero=missing, smallest_exception=min(missing, default=None))


if __name__ == "__main__":
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else (DEFAULT if DEFAULT.exists() else None)
    h1 = read_h1(source)
    result = dict(scope="Finite checks only. Last k//2 decimal digits of 5^k, units at position 0.",
                  modulus=1024, h1_residue_count=len(h1), H1=check(200000, h1),
                  unfiltered=check(10000))
    output = json.dumps(result, indent=2) + "\n"
    (HERE / "samples38.json").write_text(output, encoding="utf-8")
    print(output)
    sys.exit(int(bool(result["H1"]["no_zero"])))
