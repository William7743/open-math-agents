from math import isqrt
from pathlib import Path
import json

def search():
    for p in range(3,102,2):
        if any(p%i==0 for i in range(2,isqrt(p)+1)):
            continue
        for r in range(2,p-1,2):
            s=0
            for b in range(1,p):
                if s==pow(b,r,p):
                    break
                s=(s+pow(b,r,p))%p
            else:
                if sum(pow(i,r-1,p) for i in range(1,p//2+1))%p:
                    yield p,r

A=list(search())

def cover(values,pairs):
    left=set(values)
    sets={a:{t for t in left if t%(a[0]-1)==a[1]} for a in pairs}
    chosen=[]
    while left:
        a=max(sets,key=lambda a:len(sets[a]&left))
        if not sets[a]&left:
            break
        chosen.append(a)
        left-=sets[a]
    for a in chosen[::-1]:
        if sets[a]<=set().union(*(sets[b] for b in chosen if b!=a)):
            chosen.remove(a)
    return chosen,sorted(left)

def stats(pairs):
    return dict(count=len(pairs),max_prime=max(p for p,r in pairs),pairs=pairs)

steps=[]
route=[]
for d,e in [(2,4),(4,12),(12,24),(24,120)]:
    for L in range(e,100*e,e):
        targets=[t for t in range(0,L,d) if t%e]
        pairs,miss=cover(targets,[a for a in A if L%(a[0]-1)==0])
        if not miss:
            break
    assert not miss
    route+=pairs
    steps.append(dict(d=d,next_divisor=e,period=L,coverage=[
        dict(p=p,r=r,t=[t for t in targets if t%(p-1)==r]) for p,r in pairs]))

bounds={}
for pmax in sorted({p for p,r in A if p>=31}):
    pool=[a for a in A if a[0]<=pmax]
    misses=[k for k in range(120,50001,120) if not any(k%(p-1)==r for p,r in pool)]
    bounds[str(pmax)]=dict(count=len(misses),first=misses[:10])
    if not misses:
        break
extra,miss=cover(range(120,50001,120),pool)
selected=route+extra


# Independent direct sums, including b=1. Only the selected pairs are needed.
assert __debug__, "Run without -O"
checks=[]
for p,r in selected:
    assert p%2 and all(p%i for i in range(2,p))
    assert 2<=r<=p-3 and r%2==0
    diffs=[(sum(i**r for i in range(b))-b**r)%p for b in range(1,p)]
    half=sum(i**(r-1) for i in range(1,(p+1)//2))%p
    assert all(diffs) and half
    checks.append(dict(p=p,r=r,half_sum_mod_p=half,nonzero_differences=len(diffs)))
d=2
for step in steps:
    e,L=step['next_divisor'],step['period']
    assert step['d']==d and e%d==0 and L%e==0
    seen=set()
    for row in step['coverage']:
        p,r=row['p'],row['r']
        assert (p,r) in selected and L%(p-1)==0
        assert all(t%(p-1)==r for t in row['t'])
        seen.update(row['t'])
    assert seen=={t for t in range(0,L,d) if t%e}
    d=e
uncovered=[k for k in range(2,50001,2) if all(k%(p-1)!=r for p,r in selected)]
assert not uncovered
data=dict(rule="Pair [p,r] excludes k mod (p-1) = r. Each step covers every multiple of d below period not divisible by next_divisor.",
          cascade=stats(route),steps=steps,finite_test=dict(first=2,last=50000,stride=2,
          tested=25000,uncovered=uncovered,**stats(selected)),checks=checks,
          uncovered_by_prime_ceiling=bounds)
path=Path(__file__).with_suffix('.json')
if path.exists():
    assert json.loads(path.read_text(encoding='utf8'))==json.loads(json.dumps(data))
else:
    path.write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
print('Verified',len(route),'cascade pairs,',len(selected),'total pairs, max p',pmax,'uncovered',uncovered)

