"""Generate Lean certificate data for the five fixed quadruplet centers."""

import argparse
from math import factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parent
START = 50_002
LIMIT = 512
CENTERS = (34_842, 55_332, 67_212, 69_492, 79_692)


def packed_lookup(values, bits, index_name):
    block_size = 128
    blocks = [
        hex(sum(value << (bits * j) for j, value in enumerate(values[i:i + block_size])))
        for i in range(0, len(values), block_size)
    ]

    def tree(lo, hi):
        if lo + 1 == hi:
            return blocks[lo]
        mid = (lo + hi) // 2
        return f"(if block < {mid} then {tree(lo, mid)} else {tree(mid, hi)})"

    block_binding = f"  let block := {index_name} / {block_size}\n" if len(blocks) > 1 else ""
    return (block_binding + f"  let packed : ℕ := {tree(0, len(blocks))}\n"
            f"  (packed >>> ({bits} * ({index_name} % {block_size}))) % {1 << bits}")


def generate(last, output):
    limit = max(LIMIT + 1, 3 * last + 8)
    phi = list(range(limit + 1))
    factor = [0] * (limit + 1)
    prime = bytearray(limit + 1)
    for p in range(2, limit + 1):
        if phi[p] == p:
            prime[p] = 1
            for j in range(p, limit + 1, p):
                phi[j] -= phi[j] // p
                if j > p and not factor[j]:
                    factor[j] = p
    quadruplets = {}
    for center in CENTERS:
        t, rem = divmod(center, 30)
        if rem != 12 or not all(prime[30*t + r] for r in (11, 13, 17, 19)):
            raise ValueError(f"Center {center} does not give a prime quadruplet")
        quadruplets[center] = t
    rows = []
    used_factors = [0] * last
    used_quads = set()
    for n in range(START, last + 1, 2):
        for x in range(1, n):
            t = quadruplets.get(3 * phi[x] + phi[n-x])
            if t is not None:
                break
        else:
            raise ValueError(f"No certificate for {n}")
        rows.append((x, t))
        used_quads.add(t)
        for a in (x, n-x):
            while factor[a]:
                p = factor[a]
                used_factors[a] = p
                a //= p
    ordered = sorted(used_quads)
    q_index = {t: i for i, t in enumerate(ordered)}
    stride = 1 << (len(ordered)-1).bit_length()
    witnesses = [x * stride + q_index[t] for x, t in rows]
    quads = hex(sum(t << (14*i) for i, t in enumerate(ordered)))
    blocks = []
    joins = []
    for i in range(0, len(rows), 128):
        m = min(128, len(rows) - i)
        name = f"block{i}"
        blocks.append((name, i, i+m))
        joins.append(f"private theorem {name} : Band {i} {i+m} :=\n"
                     f"  checkedBand {i} {m} (by decide +kernel)\n")
    layers = 0
    while len(blocks) > 1:
        next_layer = []
        for j in range(0, len(blocks)-1, 2):
            a, lo, _ = blocks[j]
            b, _, hi = blocks[j+1]
            name = f"joined{layers}_{j}"
            joins.append(f"private theorem {name} : Band {lo} {hi} := joinBands {a} {b}")
            next_layer.append((name, lo, hi))
        if len(blocks) % 2:
            next_layer.append(blocks[-1])
        blocks = next_layer
        layers += 1
    replacements = {
        "SMALL_PRIMES": hex(sum(1 << i for i in range(LIMIT + 1) if prime[i])),
        "DENOMINATOR": str(factorial(LIMIT)),
        "FACTOR_TABLE": packed_lookup(used_factors, max(used_factors).bit_length(), "n"),
        "WITNESS_TABLE": packed_lookup(witnesses, max(witnesses).bit_length(), "i"),
        "QUAD_LITERAL": quads,
        "QUAD_COUNT": str(len(ordered)),
        "CENTERS": str(list(CENTERS)),
        "STRIDE": str(stride),
        "BLOCKS": "\n".join(joins),
        "ROOT_BAND": blocks[0][0],
        "LAST": str(last),
    }
    template = (ROOT / "Certificate20.template").read_text(encoding="utf-8")
    for key, val in replacements.items():
        template = template.replace(f"@{key}@", val)
    (ROOT / output).write_text(template, encoding="utf-8")
    print(f"{len(rows)} rows through {last}, {len(ordered)} quadruplets;"
          f" largest witness {max(x for x, _ in rows)}, max t {max(ordered)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last", type=int, default=100_000)
    parser.add_argument("--output", default="Certificate20.lean")
    args = parser.parse_args()
    if args.last < START or args.last > 100_000 or args.last % 2:
        parser.error("last must be an even number in [50002, 100000]")
    generate(args.last, args.output)
