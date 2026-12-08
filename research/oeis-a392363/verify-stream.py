from pathlib import Path
import json,sys
from itertools import permutations

def prove_coverage(n,host):
    H=set(map(tuple,host))
    assert len(H)==len(host)
    def adjacent(p):
        x,y=p
        return [(x,y-1),(x,y+1),(x+(1 if not (x+y)%2 else -1),y)]
    reached=set()
    stack=[next(iter(H))]
    while stack:
        p=stack.pop()
        if p in reached:continue
        reached.add(p)
        stack.extend(q for q in adjacent(p) if q in H)
    assert reached==H
    def lift(p):
        x,y=p;s=(x+y)%2
        return ((s-x+y)//2,(s-x-y)//2,x)
    def project(v):return (v[2],v[0]-v[1])
    transforms=[(lift(p),perm) for p in sorted(H) for perm in permutations(range(3))]
    def mask(p):
        v=lift(p)
        assert project(v)==p
        out=0
        for i,(a,perm) in enumerate(transforms):
            sign=1-2*sum(a)
            if project(tuple(a[j]+sign*v[perm[j]] for j in range(3))) in H:out|=1<<i
        return out
    cells=[(r,c) for r in range(1-n,n) for c in range(1-n,n)]
    idx={p:i for i,p in enumerate(cells)}
    adj=[sum(1<<idx[q] for q in adjacent(p) if q in idx) for p in cells]
    cover=[mask(p) for p in cells]
    root=idx[0,0]
    def enumerate_from(size,frontier,seen,placements):
        # Earlier siblings are forbidden throughout a branch. New frontier
        # entries are disjoint from both already chosen and earlier candidates.
        if size==n:return 1
        total=0
        while frontier:
            v=frontier & -frontier; frontier ^= v
            i=v.bit_length()-1; candidates=placements & cover[i]
            if not candidates:raise AssertionError(('uncovered extendible pattern',size+1))
            extra=adj[i] & ~seen
            total+=enumerate_from(size+1,frontier|extra,seen|extra,candidates)
        return total
    count=enumerate_from(1,adj[root],adj[root]|(1<<root),cover[root])
    return len(H),count

if __name__=='__main__':
    for file in sys.argv[1:]:
        p=Path(file); n=int(p.stem.removeprefix('witness') or '9')
        area,count=prove_coverage(n,json.loads(p.read_text()))
        print(f'{n=}, area={area}, all {count} rooted shapes covered: PASS',flush=True)
