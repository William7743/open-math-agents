"""Run with Python 3.12. Standard library only. Writes palette_sample.json beside this file."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from random import Random

N = 13
V = tuple(range(N))
PAIRS = tuple(combinations(V, 2))
SEED = 391213
LIMIT = 512


def translates(n, *bases):
    return [tuple(sorted((v + a) % n for v in base))
            for base in bases for a in range(n)]


def cases():
    yield "PG(2,3)", translates(13, (0, 1, 3, 9))
    yield "Fano on 0..6", translates(7, (0, 1, 3))
    yield "cyclic STS(13)", translates(13, (0, 1, 4), (0, 2, 7))
    rng = Random(SEED)
    for i in range(24):
        free = set(PAIRS)
        blocks = []
        for j in range(4 + i % 12):
            k = 3 + i % 4 if j == 0 else rng.choice([3, 3, 4, 5, 6])
            while k >= 3:
                options = [b for b in combinations(V, k)
                           if free.issuperset(combinations(b, 2))]
                if options:
                    b = rng.choice(options)
                    blocks.append(b)
                    free.difference_update(combinations(b, 2))
                    break
                k -= 1
            else:
                break
        yield f"random-{i:02}", blocks


def complete(blocks):
    assert all(len(b) >= 3 and tuple(sorted(set(b))) == b and set(b) <= set(V)
               for b in blocks)
    used = Counter(p for b in blocks for p in combinations(b, 2))
    pairs = [p for p in PAIRS if p not in used]
    used.update(pairs)
    assert used == Counter(PAIRS)
    return pairs


def verify(blocks, pairs, perm, colors):
    assert sorted(perm) == list(V) and len(colors) == len(blocks)
    seen = [set() for _ in V]
    for b in blocks + pairs:
        c = colors[blocks.index(b)] if len(b) > 2 else sum(perm[v] for v in b) % N
        assert c in V
        for v in b:
            assert c not in seen[v]
            seen[v].add(c)


def search(blocks, pairs, perm):
    banned = [0] * N
    for u, v in pairs:
        bit = 1 << ((perm[u] + perm[v]) % N)
        banned[u] |= bit
        banned[v] |= bit
    masks = []
    for b in blocks:
        mask = (1 << N) - 1
        for v in b:
            mask &= ~banned[v]
        if not mask:
            return None
        masks.append(mask)
    neighbors = [{j for j, a in enumerate(blocks) if i != j and set(a).intersection(b)}
                 for i, b in enumerate(blocks)]
    colors = [-1] * len(blocks)

    def visit(todo, allowed):
        if not todo:
            return True
        i = min(todo, key=lambda j: (allowed[j].bit_count(), -len(neighbors[j]), j))
        remaining = todo - {i}
        choices = allowed[i]
        while choices:
            bit = choices & -choices
            choices ^= bit
            updated = allowed.copy()
            for j in neighbors[i] & remaining:
                updated[j] &= ~bit
                if not updated[j]:
                    break
            else:
                colors[i] = bit.bit_length() - 1
                if visit(remaining, updated):
                    return True
        return False

    return colors if visit(set(range(len(blocks))), masks) else None


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable verification.")
    records = []
    for index, (name, blocks) in enumerate(cases()):
        pairs = complete(blocks)
        if index < 3:
            assert (len(blocks), len(pairs)) == [(13, 0), (7, 57), (26, 0)][index]
        rng = Random(SEED + index + 1)
        perm = list(V)
        for attempt in range(1, LIMIT + 1):
            if attempt > 1:
                rng.shuffle(perm)
            colors = search(blocks, pairs, perm)
            if colors is not None:
                verify(blocks, pairs, perm, colors)
                break
        records.append(dict(name=name, blocks=blocks, binary_count=len(pairs),
                            status="found" if colors is not None else "not found",
                            attempts=attempt, permutation=perm, colors=colors))
    output = dict(seed=SEED, attempt_limit=LIMIT,
                  convention="permutation[v] labels v. Identity first, then shuffles with seed + 1 + zero-based case index. Last permutation shown if not found. Colors follow block order. Every uncovered pair receives the sum of its labels modulo 13.",
                  found=sum(r["status"] == "found" for r in records),
                  total=len(records), cases=records)
    Path(__file__).with_suffix(".json").write_text(json.dumps(output, indent=2) + "\n",
                                                  encoding="utf-8")
    print(output["found"], "of", len(records), "found")
    print([(r["name"], r["attempts"], r["status"]) for r in records])


if __name__ == "__main__":
    main()
