from itertools import permutations
from functools import lru_cache
import json,sys

def nbr(z):
    r,c=z
    return ((r,c-1),(r,c+1),(r+1-2*((r+c)%2),c))

def lift(p):
    r,c=p; s=(r+c)%2
    return ((s-r+c)//2,(s-r-c)//2,r)

def check(data,k):
    A,*pieces=[{(-y,2*x+y+d) for x,y,d in row} for row in [data['anchor']]+data['pieces']]
    n=len(A); budget=k-n; radius=k-2*n+1
    for P in [A]+pieces:
        assert len(P)==n
        D={next(iter(P))}
        for _ in range(n-1): D|={q for z in D for q in nbr(z)}&P
        assert D==P
    # paths[v] holds interiors of all simple paths of length <=radius
    # from an anchor cell to v, with no later anchor cells.
    paths={}
    def walk(path):
        paths.setdefault(path[-1],set()).add(frozenset(path[1:-1]))
        if len(path)<=radius:
            for v in nbr(path[-1]):
                if v not in A and v not in path:walk(path+(v,))
    for z in A:walk((z,))
    perms=list(permutations(range(3))); indices={}
    def bits(points):
        out=0
        for z in points:out|=1<<indices.setdefault(z,len(indices))
        return out
    def family(P):
        options=set(); visited=set()
        for v in P:
            o=lift(v)
            disps=[tuple(q[j]-o[j] for j in range(3)) for q in map(lift,P)]
            for z in paths:
                a=lift(z);sign=1 if (sum(a)-sum(o))%2==0 else -1
                for prm in perms:
                    cs=[tuple(a[j]+sign*q[prm[j]] for j in range(3)) for q in disps]
                    cells=frozenset((r,b-c) for b,c,r in cs)
                    if cells in visited:continue
                    visited.add(cells)
                    out=cells-A
                    if cells&A:options.add(bits(out));continue
                    for end in cells & paths.keys():
                        for mid in paths[end]:
                            if len(out|mid)<=budget:options.add(bits(out|mid))
        keep=[]
        for x in sorted(options,key=int.bit_count):
            if not any(y&x==y for y in keep):keep.append(x)
        return keep
    groups=sorted(map(family,pieces),key=len)
    @lru_cache(maxsize=39500)
    def feasible(used):
        best=None
        for group in groups:
            valid=[]
            for option in group:
                union=used|option
                if union==used:break
                if union.bit_count()<=budget:valid.append(union)
            else:
                if not valid:return False
                if best is None or len(valid)<len(best):best=valid
        return best is None or any(feasible(t) for t in set(best))
    assert not feasible(0)
    print(n,k,'UNSAT',len(groups),'groups',feasible.cache_info(),flush=True)

if __name__=='__main__':
    check(json.load(open(sys.argv[1])),int(sys.argv[2]))
