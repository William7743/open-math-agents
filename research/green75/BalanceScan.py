"""Exact imbalance checks on a 3-by-3 grid and positive two-ray examples."""

from itertools import combinations, product

Point = tuple[int, int]


def crossing(p: Point, q: Point, x: Point) -> int:
    return (q[0] - p[0]) * (x[1] - p[1]) - (q[1] - p[1]) * (x[0] - p[0])


def line_counts(points: tuple[Point, ...], p: Point, q: Point) -> tuple[int, int, int]:
    left = right = on_line = 0
    for x in points:
        side = crossing(p, q, x)
        left += side > 0
        right += side < 0
        on_line += side == 0
    return left, right, on_line


def scan_grid() -> None:
    grid = tuple(product(range(3), repeat=2))
    checked = with_triple = 0
    worst = worst_triple = -1
    worst_example = worst_triple_example = ()
    for size in range(2, len(grid) + 1):
        for points in combinations(grid, size):
            best = size
            has_triple = False
            for p, q in combinations(points, 2):
                left, right, on_line = line_counts(points, p, q)
                best = min(best, abs(left - right))
                has_triple |= on_line >= 3

            if 3 * best > size + 1:
                raise AssertionError(f"3 * {best} > {size} + 1 for {points}")
            checked += 1
            if best > worst:
                worst, worst_example = best, points
            if has_triple:
                with_triple += 1
                if best > worst_triple:
                    worst_triple, worst_triple_example = best, points

    print(f"3x3 grid: {checked} subsets passed 3 * min_imbalance <= |X| + 1")
    print(f"Maximum min_imbalance: {worst}, attained by {worst_example}")
    print(
        f"With a collinear triple: {with_triple} subsets, "
        f"maximum {worst_triple} attained by {worst_triple_example}"
    )


def scan_median_examples() -> None:
    examples = (
        ((1, 3, 5, 9), (2, 4, 6), ((10, 10), (11, 10), (15, 4))),
        ((1, 5, 8), (1, 2, 6, 9), ((-2, 1), (1, -3), (9, 9), (5, 6))),
        ((1, 2, 4, 7), (1, 3, 5, 8), ((-2, -2), (11, 2))),
        ((2, 3, 5), (1, 2, 7), ((-1, -1), (2, 4), (8, 8))),
    )
    for horizontal, vertical, extras in examples:
        xs, ys = sorted(horizontal), sorted(vertical)
        p = (xs[(len(xs) - 1) // 2], 0)
        q = (0, ys[len(ys) // 2])
        axes = tuple((x, 0) for x in xs) + tuple((0, y) for y in ys)
        points = axes + extras
        if len(set(points)) != len(points):
            raise AssertionError(f"Repeated point in median example: {points}")

        axis_left, axis_right, _ = line_counts(axes, p, q)
        left, right, _ = line_counts(points, p, q)
        base = abs(axis_left - axis_right)
        total = abs(left - right)
        bound = 1 + len(extras)
        if base > 1 or total > bound:
            raise AssertionError(f"Invalid median bound for {points}, line {(p, q)}")
        print(
            f"Rays {len(xs)} + {len(ys)}, extras {len(extras)}, line {(p, q)}: "
            f"axes {base}, total {total} <= {bound}"
        )


if __name__ == "__main__":
    scan_grid()
    scan_median_examples()
