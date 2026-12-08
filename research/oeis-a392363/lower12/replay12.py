"""Generate the 12-iamond certificate independently using cube symmetries."""
from itertools import permutations
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory
import argparse
import json
import os

def adjacent(cell):
    x,y,d = cell
    return {(x,y,1-d),(x+2*d-1,y,1-d),(x,y+2*d-1,1-d)}

def expand(initial, rounds, allowed=None):
    found = set(initial)
    for _ in range(rounds):
        discovered = {q for p in found for q in adjacent(p)}
        found.update(discovered if allowed is None else discovered & allowed)
    return found

def encode(piece):
    return [(3*x+1+d,3*y+1+d,-3*x-3*y-2-2*d) for x,y,d in piece]

def placements(piece, anchor, targets, index):
    cube = encode(piece)
    all_masks = set()
    for i,j,_ in permutations(range(3)):
        for sign in (-1,1):
            form = [(sign*p[i]//3,sign*p[j]//3,sign*p[i]%3-1) for p in cube]
            for a,b,d in form:
                for x,y,e in targets:
                    if d==e:
                        placed = {(u+x-a,v+y-b,f) for u,v,f in form}
                        all_masks.add(frozenset(index[p] for p in placed-anchor))
    minimal = []
    for mask in sorted(all_masks,key=lambda m:(len(m),sorted(m))):
        if not any(prior < mask for prior in minimal):
            minimal.append(mask)
    return minimal

def formatted(groups):
    yield str(len(groups))
    for group in groups:
        yield str(len(group))
        for mask in group:
            yield " ".join(map(str,(len(mask),*sorted(mask))))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cxx", default=os.environ.get("CXX", "c++"),
                        help="GCC- or Clang-style C++20 compiler executable")
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    data = json.loads((source / "core.json").read_text(encoding="utf-8"))
    anchor = frozenset(map(tuple,data["anchor"]))
    pieces = [frozenset(map(tuple,p)) for p in data["pieces"]]
    for piece in [anchor,*pieces]:
        assert len(piece)==12 and all(d in (0,1) for x,y,d in piece)
        assert expand({next(iter(piece))},11,piece)==piece
    targets = expand(anchor,7)
    domain = sorted(expand(anchor,18)-anchor)
    index = {p:j for j,p in enumerate(domain)}
    groups = [placements(piece,anchor,targets,index) for piece in pieces]
    print(f"Independently generated {len(groups)} groups and "
          f"{sum(map(len, groups))} minimal placements.", flush=True)

    with TemporaryDirectory(prefix="iamond12-") as directory:
        work = Path(directory).resolve()
        data_file = work / "groups.txt"
        binary = work / ("union12.exe" if os.name == "nt" else "union12")
        data_file.write_text("\n".join(formatted(groups)) + "\n", encoding="ascii")
        cxx_flags = ["-std=c++20", "-O3"]
        if os.name == "nt":
            cxx_flags.append("-static")
        run([args.cxx, *cxx_flags, str(source / "union12.cpp"),
             "-o", str(binary)], check=True)
        result = run([str(binary), str(data_file)], check=True, text=True,
                     stdout=PIPE)
        print(result.stdout, end="")
        verdict, separator, count = result.stdout.strip().partition(" ")
        if verdict != "UNSAT" or not separator or not count.isdecimal():
            raise SystemExit("The search did not return UNSAT.")


if __name__=="__main__":
    main()


