# Polyiamond bounds for OEIS A392363

Original problem by @max-otc. Let a(n) be the least area of a finite
edge-connected host in the triangular lattice that contains a copy of every
edge-connected n-cell polyiamond, allowing translations, rotations and reflections.

| n | Bounds checked by this bundle |
|---|---|
| 9 | a(9) = 19 |
| 11 | 26 <= a(11) <= 28 |
| 12 | 31 <= a(12) <= 33 |
| 13 | a(13) <= 38 |
| 14 | a(14) <= 44 |

## Computational certificates

Run the commands below from this directory with Python 3.10 or newer and
assertions enabled. The witness checker enumerates all connected shapes rooted
at the origin and verifies that each shape can be mapped into the stated host.
The five expected rooted counts are 8,271, 77,088, 235,014, 716,261 and 2,182,257.

```sh
python verify-stream.py witness/witness.json witness/witness11.json witness/witness12.json witness/witness13.json witness/witness14.json
```

The three obstruction cores use triples (x,y,d) for brick-wall cells
(r,c) = (-y,2x+y+d). Their three neighbors are (x,y,1-d),
(x+2d-1,y,1-d) and (x,y+2d-1,1-d). In cube coordinates
(3x+1+d,3y+1+d,-3x-3y-2-2d), all orientations are given by permutations
and simultaneous sign reversal. Translations with all coordinates divisible
by three give the remaining symmetries. Normalize a host by fixing a realized
copy of the anchor. Each piece then yields a finite family of sets of required
cells outside the anchor. The replays check that no union, formed by taking one
set per piece, fits the available budget.

- **n = 9, capacity 18.** A copy overlaps the anchor or uses the nine remaining
  cells and touches the anchor by an edge. Keep all possible unions of at most
  nine extra cells after each piece. The final layer is empty.
- **n = 11, capacity 25.** A copy disjoint from the anchor must have an
  in-host connecting path of at most four edges, because the two pieces use
  22 of the 25 cells. Enumerate placements and connecting paths, allowing
  at most 14 extra cells in their union. The independent SAT replay also
  requires the Python package `python-sat` with the `Cadical195` backend.
- **n = 12, capacity 30.** Every host cell lies within distance 18 of the
  anchor. A disjoint copy must come within seven edges of the anchor, because
  the two pieces use 24 cells and leave at most six path interior cells.
  Enumerate placements meeting that radius-seven neighborhood and search
  over unions of at most 18 extra cells. The replay regenerates the 54 groups
  and 47,591 minimal placement sets, compiles the C++ search in a temporary
  directory and requires an `UNSAT` verdict. Use GCC or Clang with C++20
  support. Select a compiler with `--cxx g++` or the `CXX` environment
  variable. The search has a 55-second limit and a timeout fails replay.

```sh
python lower9/replay.py 18
python verify-obstruction.py lower9/core18.json 18
python verify-bridges.py lower11/core_dfs.json 25
python lower12/replay12.py --cxx g++
```

## Lean proof sources

The modules in `lean/` formalize the lattice and its automorphisms,
padding of connected shapes, a coordinate diameter bound, correctness of the
finite placement check, and the completeness of the rooted catalogue. Their
kernel-checked statements are supporting lemmas. The numerical bounds above
are established by the computational certificates.

Use Lean 4.33.1 and Mathlib v4.33.1 (revision
`0df444a360eaa60ab8c11dca51a86af692955474`). In an existing Lake project
with that toolchain and built Mathlib dependencies, run the following in a
POSIX shell. Set `bundle` to the absolute path to this supplement.

```sh
bundle=/absolute/path/to/supplement
export LEAN_PATH="$bundle/lean:$(lake env printenv LEAN_PATH)"
cd "$bundle/lean"
for module in IamondBase IamondMove IamondOrient IamondRigid IamondPad BoxDiameter Placement GrowthCert Catalogue
do
    lean +leanprover/lean4:v4.33.1 -o "$module.olean" "$module.lean" || exit 1
done
```
