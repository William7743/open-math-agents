"""Replay a finite obstruction using cube-coordinate symmetries and set unions."""
from itertools import permutations, product
from pathlib import Path
import json
import sys

if sys.argv[1:] != ["18"]:
    raise SystemExit("Usage: python lower9/replay.py 18")
CAPACITY = 18
DATA = json.loads(Path(__file__).with_name("core18.json").read_text())
ANCHOR, *PIECES = [frozenset(map(tuple, p)) for p in [DATA["anchor"], *DATA["pieces"]]]

def neighbors(cell):
    x, y, d = cell
    step = 2*d-1
    return frozenset(((x, y, 1-d), (x+step, y, 1-d), (x, y+step, 1-d)))

def check_piece(piece):
    assert len(piece) == 9
    assert all(d in (0, 1) for x, y, d in piece)
    seen = {next(iter(piece))}
    for _ in range(8):
        seen |= set().union(*(neighbors(p) for p in seen)) & piece
    assert seen == piece

def orientations(piece):
    cube = [(3*x+1+d, 3*y+1+d, -3*x-3*y-2-2*d) for x,y,d in piece]
    for i, j, _ in permutations(range(3)):
        for sign in (1, -1):
            yield frozenset((sign*q[i]//3, sign*q[j]//3, sign*q[i]%3-1) for q in cube)

def canonical(piece):
    normalized = []
    for form in orientations(piece):
        left = min(x for x,y,d in form)
        bottom = min(y for x,y,d in form)
        normalized.append(tuple(sorted((x-left,y-bottom,d) for x,y,d in form)))
    return min(normalized)

def placements(piece, limit):
    targets = ANCHOR
    if limit == 9:
        targets |= set().union(*(neighbors(p) for p in ANCHOR))
    choices = set()
    for form in orientations(piece):
        for x, y, d in targets:
            for a, b, e in form:
                if d == e:
                    outside = frozenset((u+x-a, v+y-b, f) for u,v,f in form) - ANCHOR
                    if len(outside) <= limit:
                        choices.add(outside)
    return choices

def layers(pieces, limit):
    unions = {frozenset()}
    for piece in pieces:
        choices = placements(piece, limit)
        unions = {host | choice for host, choice in product(unions, choices)
                  if len(host | choice) <= limit}
        print(f"{len(choices)} placements, {len(unions)} surviving unions")
    return unions

def return_paths(path):
    if len(path) == 6:
        return {path} if path[0] in neighbors(path[-1]) else set()
    return set().union(*(return_paths(path+(p,)) for p in neighbors(path[-1]) if p not in path))

def check_face_propagation():
    origin = (0,0,0)
    ring = neighbors(origin)
    for a in ring:
        pair_cycles = [return_paths((a,origin,b)) for b in ring-{a}]
        assert all(len(options) == 1 for options in pair_cycles)
        cycles = set().union(*pair_cycles)
        assert {cycle[1] for cycle in cycles} | {cycle[5] for cycle in cycles} == neighbors(a)
    print("Unique 6-cycle through each two-edge path, with star propagation verified.")

if __name__ == "__main__":
    all_pieces = (ANCHOR, *PIECES)
    for piece in all_pieces:
        check_piece(piece)
    assert len({canonical(piece) for piece in all_pieces}) == len(all_pieces)
    print(f"{len(all_pieces)} distinct connected nine-cell classes.")
    check_face_propagation()
    assert not layers(PIECES, CAPACITY-9)

