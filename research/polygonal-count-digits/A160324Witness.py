"""Find and recheck witnesses for OeisA160324.a using local arithmetic."""

import argparse
from collections.abc import Callable
from itertools import count
import json
from math import isqrt
from pathlib import Path


def values_up_to(formula: Callable[[int], int], limit: int) -> list[int]:
    values = []
    for i in count():
        value = formula(i)
        if value > limit:
            return values
        values.append(value)


def summands(limit: int) -> tuple[list[int], list[int], list[int]]:
    return (
        values_up_to(lambda x: x * x, limit),
        values_up_to(lambda y: y * (3 * y - 1) // 2, limit),
        values_up_to(lambda z: z * (2 * z - 1), limit),
    )


def packed_prefix(limit: int) -> tuple[bytes, int]:
    squares, pentagons, hexagons = summands(limit)
    # For each pentagon and hexagon there is at most one square at a given degree.
    width = ((len(pentagons) * len(hexagons)).bit_length() + 7) // 8

    def pack(values: list[int]) -> int:
        data = bytearray(width * (values[-1] + 1))
        for value in values:
            data[width * value] = 1
        return int.from_bytes(data, 'little')

    product = pack(squares) * pack(pentagons) * pack(hexagons)
    data = product.to_bytes(width * (squares[-1] + pentagons[-1] + hexagons[-1] + 1), 'little')
    return data[: width * (limit + 1)], width


def exact_count(n: int) -> int:
    # Use the triangular-number definitions and test the remaining square exactly.
    pentagons = values_up_to(lambda y: y + 3 * (y * (y - 1) // 2), n)
    hexagons = values_up_to(lambda z: z + 4 * (z * (z - 1) // 2), n)
    if n < 1_000_000:
        total = 0
        for pentagon in pentagons:
            remaining = n - pentagon
            for hexagon in hexagons:
                if hexagon > remaining:
                    break
                square = remaining - hexagon
                total += isqrt(square) ** 2 == square
        return total

    import numpy as np

    is_square = np.zeros(n + 1, dtype=bool)
    roots = np.arange(isqrt(n) + 1, dtype=np.int64)
    is_square[roots * roots] = True
    hexagons = np.asarray(hexagons, dtype=np.int64)
    total = 0
    for pentagon in pentagons:
        remaining = n - pentagon
        end = hexagons.searchsorted(remaining, side='right')
        total += int(np.count_nonzero(is_square[remaining - hexagons[:end]]))
    return total


def prefix_witnesses(limit: int, max_count: int) -> dict:
    data, width = packed_prefix(limit)
    witnesses = {}
    for n in range(limit + 1):
        start = width * n
        value = int.from_bytes(data[start : start + width], 'little')
        if 1 <= value <= max_count and value not in witnesses:
            witnesses[value] = n
    return {
        'method': 'exhaustive exact prefix via carry-free integer convolution',
        'limit': limit,
        'requested_counts': [1, max_count],
        'witnesses': sorted(witnesses.items()),
        'binary_block_checks': verify_binary_blocks(witnesses),
    }


def verify_binary_blocks(witnesses: dict[int, int]) -> list[dict]:
    """Use a common pair of bitsets for the witnesses in each dyadic count block."""
    checks = []
    for bit in range(max(witnesses, default=0).bit_length()):
        lower, stop = 1 << bit, 1 << (bit + 1)
        group = [(k, n) for k, n in witnesses.items() if lower <= k < stop]
        if not group:
            continue
        attaining_count, bound = max(group, key=lambda row: row[1])
        squares, pentagons, hexagons = summands(bound)
        square_bits = sum(1 << value for value in squares)
        reversed_hexagon_bits = sum(1 << (bound - value) for value in hexagons)
        for k, n in group:
            actual = sum(
                (square_bits & (reversed_hexagon_bits >> (bound - n + value))).bit_count()
                for value in pentagons if value <= n
            )
            if k != actual:
                raise ValueError(f'Bitset check found a({n}) = {actual}, expected {k}')
        checks.append({
            'count_interval': [lower, min(stop - 1, max(k for k, _ in group))],
            'rows': len(group),
            'bound': bound,
            'attaining_count': attaining_count,
        })
    return checks


def fft_witness(limit: int, target: int) -> dict:
    import numpy as np

    squares, pentagons, hexagons = summands(limit)
    needed = 3 * (limit // 3) + 1
    length = min(factor << ((needed - 1) // factor).bit_length() for factor in (1, 3, 5))

    def spectrum(values: list[int], residue: int):
        # The index is floor(value / 3). The residue combinations used below sum to 2.
        signal = np.zeros(length, dtype=np.float32)
        indices = [value // 3 for value in values if value % 3 == residue]
        signal[indices] = 1
        return np.fft.rfft(signal)

    print(f'FFT length {length:,}, searching n ≡ 2 (mod 3) up to {limit:,}', flush=True)
    total = spectrum(pentagons, 2)
    square0 = spectrum(squares, 0)
    hexagon0 = spectrum(hexagons, 0)
    total *= square0
    total *= hexagon0
    square1 = spectrum(squares, 1)
    hexagon1 = spectrum(hexagons, 1)

    square0 *= hexagon1
    hexagon0 *= square1
    square0 += hexagon0
    del hexagon0
    square0 *= spectrum(pentagons, 1)
    total += square0
    del square0

    square1 *= hexagon1
    del hexagon1
    square1 *= spectrum(pentagons, 0)
    total += square1
    del square1

    values = np.fft.irfft(total, length)[: (limit + 1) // 3]
    del total
    candidates = []
    peak = 0
    for start in range(0, len(values), 1_000_000):
        block = values[start : start + 1_000_000]
        peak = max(peak, int(round(float(np.max(block)))))
        matches = np.flatnonzero(np.abs(block - target) < 0.5)
        candidates.extend(3 * (start + int(idx)) + 2 for idx in matches)
    del values

    witnesses = []
    for n in candidates:
        if exact_count(n) == target:
            witnesses.append((target, n))
            break
    return {
        'method': 'FFT candidate search with independent exact count',
        'limit': limit,
        'residue': [2, 3],
        'requested_count': target,
        'rounded_maximum': peak,
        'candidate_count': len(candidates),
        'witnesses': witnesses,
    }


def verify(results: dict) -> None:
    for expected, n in results['witnesses']:
        actual = exact_count(n)
        if expected != actual:
            raise ValueError(f'a({n}) = {actual}, expected {expected}')
    print(f"Verified {len(results['witnesses'])} witnesses by integer counting", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    prefix = commands.add_parser('prefix')
    prefix.add_argument('--limit', type=int, default=100_000)
    prefix.add_argument('--max-count', type=int, default=256)
    prefix.add_argument('--out', type=Path, required=True)
    fft = commands.add_parser('fft')
    fft.add_argument('--limit', type=int, default=64_000_000)
    fft.add_argument('--count', type=int, default=8192)
    fft.add_argument('--out', type=Path, required=True)
    check = commands.add_parser('verify')
    check.add_argument('files', type=Path, nargs='+')
    args = parser.parse_args()

    if args.command == 'verify':
        for file in args.files:
            results = json.loads(file.read_text(encoding='utf-8'))
            verify(results)
            if 'binary_block_checks' in results:
                checks = verify_binary_blocks(dict(results['witnesses']))
                if checks != results['binary_block_checks']:
                    raise ValueError(f'Binary block metadata mismatch in {file}')
        return

    if args.command == 'prefix':
        results = prefix_witnesses(args.limit, args.max_count)
    else:
        results = fft_witness(args.limit, args.count)
    verify(results)
    args.out.write_text(json.dumps(results, separators=(',', ':')) + '\n', encoding='utf-8')
    print(f"Wrote {args.out}", flush=True)


if __name__ == '__main__':
    main()
