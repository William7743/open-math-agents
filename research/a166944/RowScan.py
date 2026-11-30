"""Scan canonical records of A166944 using exact gcd events and trial-checkable factors."""
import argparse
import json
from math import gcd, isqrt, prod
from pathlib import Path

from sympy import factorint, isprime


def scan(r):
    start = r + 2
    index = start
    offset = 2 * r - 2
    events = []
    while True:
        factors = [{int(p): e for p, e in factorint(m).items()}
                   for m in (offset - 1, offset + 1)]
        for number, decomposition in zip((offset - 1, offset + 1), factors):
            assert number < 2**64  # SymPy primality testing is deterministic here.
            assert all(isprime(p) for p in decomposition)
            assert prod(p**e for p, e in decomposition.items()) == number
        if factors == [{offset - 1: 1}, {offset + 1: 1}]:
            break
        # Multiples have the required parity exactly when the multiplier does.
        even = min(p * (2 * (index // (2 * p) + 1)) for p in factors[0])
        odd = min(p * (2 * ((index - 2 + p) // (2 * p)) + 1) + 2
                  for p in factors[1])
        next_index = min(even, odd)
        increment = gcd(next_index if next_index % 2 == 0 else next_index - 2,
                        next_index - 1 + offset)
        assert next_index > index and 1 < increment <= r
        offset += increment - 1
        index = next_index
        events.append({"n": index, "d": increment, "c": offset, "factors_before": factors})
    assert index <= 2 * r <= offset + 2
    assert gcd(offset + 1, 2 * offset + 2) == offset + 1
    answer = {
        "r": r, "k": index - start, "b": index, "c": offset,
        "even_jumps": sum(e["n"] % 2 == 0 for e in events),
        "odd_jumps": sum(e["n"] % 2 == 1 for e in events),
        "next_r": offset + 1, "primes": [offset - 1, offset + 1],
        "blocks": (r - 2) // (2 * isqrt(4 * r + 1)),
        "events": events,
    }
    return answer


def check_direct(row):
    r = row["r"]
    previous = 3 * r
    expected = [(e["n"], e["d"]) for e in row["events"]]
    expected.append((row["next_r"] + 2, row["next_r"]))
    observed = []
    for n in range(r + 3, row["next_r"] + 3):
        d = gcd(n if n % 2 == 0 else n - 2, previous)
        previous += d
        if d > 1:
            observed.append((n, d))
    assert observed == expected and previous == 3 * row["next_r"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=int, default=100)
    parser.add_argument("--max-r", type=int, default=10**18)
    parser.add_argument("--direct-limit", type=int, default=12_000_000)
    args = parser.parse_args()
    rows = []
    r = 661
    for _ in range(args.rows):
        if r > args.max_r:
            break
        row = scan(r)
        if row["next_r"] <= args.direct_limit:
            check_direct(row)
        rows.append(row)
        r = row["next_r"]
    Path(__file__).with_suffix(".json").write_text(json.dumps(rows, indent=2) + "\n")
    print(f"{len(rows)} rows, next r={r}")


if __name__ == "__main__":
    main()


