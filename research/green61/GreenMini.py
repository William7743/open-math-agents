"""Find and verify two irredundant covers of the first six triangular numbers."""

from itertools import product


def find_examples(targets, side_size):
    # Cover the first uncovered target by adjoining one summand to each color.
    pending = [(frozenset({0}), frozenset({0}))]
    seen = set()
    by_unique_count = {}
    while pending:
        B, C = pending.pop()
        if (B, C) in seen:
            continue
        seen.add((B, C))
        reps = [[(b, t - b) for b in B if t - b in C] for t in targets]
        missing = next((t for t, pairs in zip(targets, reps) if not pairs), None)
        if missing is not None:
            for b in range(missing + 1):
                left, right = B | {b}, C | {missing - b}
                if max(len(left), len(right)) <= side_size:
                    pending.append((left, right))
            continue
        if len(B) != side_size or len(C) != side_size:
            continue
        singleton = [pairs[0] for pairs in reps if len(pairs) == 1]
        if len(singleton) == len(targets):
            continue
        if {b for b, _ in singleton} == B and {c for _, c in singleton} == C:
            by_unique_count.setdefault(len(singleton), (B, C))
            if len(by_unique_count) == 2:
                return [by_unique_count[count] for count in sorted(by_unique_count, reverse=True)]
    raise RuntimeError("No pair with different counts was found")


def verify_and_print(targets, B, C):
    pairs = list(product(sorted(B), sorted(C)))
    reps = [[(b, c) for b, c in pairs if b + c == t] for t in targets]
    if not all(reps):
        raise ValueError("A target is uncovered")
    U = [i for i, choices in enumerate(reps) if len(choices) == 1]
    R = [i for i, choices in enumerate(reps) if len(choices) > 1]
    if not (U and R):
        raise ValueError("Both representation classes must occur")

    print(f"B={sorted(B)} C={sorted(C)} U={U} R={R}")
    for i, (t, choices) in enumerate(zip(targets, reps)):
        print(f"  i={i}, T_i={t}: {choices}")
    for side, name, values in [(0, "B", B), (1, "C", C)]:
        deletion = {}
        for x in sorted(values):
            remaining = {b + c for b, c in pairs if (b, c)[side] != x}
            deletion[x] = [i for i, t in enumerate(targets) if t not in remaining]
            if not deletion[x]:
                raise ValueError(f"{x} is redundant in {name}")
        print(f"  Lost indices after deleting from {name}: {deletion}")
    return len(U), len(R)


def main():
    k, side_size = 6, 4
    targets = [i * (i + 1) // 2 for i in range(k)]
    print(f"k={k}, |B|=|C|={side_size}, |B|+|C|={2 * side_size}")
    counts = set()
    for B, C in find_examples(targets, side_size):
        counts.add(verify_and_print(targets, B, C))
    if len(counts) != 2:
        raise ValueError("The examples have equal representation class sizes")


if __name__ == "__main__":
    main()
