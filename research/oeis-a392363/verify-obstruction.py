from itertools import permutations
import json,sys
from pathlib import Path

def verify(rows,k):
    def to_brick(row):
        x,y,d=row
        return (-y,2*x+y+d)
    def lift(pt):
        r,c=pt;s=(r+c)%2
        return ((s-r+c)//2,(s-r-c)//2,r)
    def adj(p):
        r,c=p
        return {(r,c+1),(r,c-1),(r+1-2*((r+c)%2),c)}
    A,*pieces=[set(map(to_brick,row)) for row in rows]
    for P in [A]+pieces:
        assert len(P)==9
        reached={next(iter(P))}
        for _ in range(8):reached |= set.union(*(adj(v) for v in reached)) & P
        assert reached==P
    slots=A|set.union(*(adj(v) for v in A)) if k==18 else A
    shifts=list(permutations(range(3)))
    indices={}
    def bits(outside):
        mask=0
        for v in outside:mask|=1<<indices.setdefault(v,len(indices))
        return mask
    allowed=k-9
    unions={0}
    for P in pieces:
        placements=set()
        for v in P:
            origin=lift(v)
            diffs=[tuple(q[j]-origin[j] for j in range(3)) for q in map(lift,P)]
            for z in slots:
                base=lift(z)
                sign=1 if (sum(base)-sum(origin))%2==0 else -1
                for perm in shifts:
                    cells=[tuple(base[j]+sign*q[perm[j]] for j in range(3)) for q in diffs]
                    outside={(c,b-a) for b,a,c in cells}-A
                    if len(outside)<=allowed:placements.add(bits(outside))
        unions={x|y for x in unions for y in placements if (x|y).bit_count()<=allowed}
        print(f'{len(placements)} possible placements; {len(unions)} surviving unions')
    assert not unions
    print(f'no connected host of {k} or fewer cells')

if __name__=='__main__':
    if len(sys.argv) != 3 or sys.argv[2] != '18':
        raise SystemExit('Usage: python verify-obstruction.py CORE_JSON 18')
    d=json.loads(Path(sys.argv[1]).read_text())
    verify([d['anchor'],*d['pieces']],int(sys.argv[2]))
