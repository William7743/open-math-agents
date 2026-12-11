"""Exact finite checks for n = 3 mod 4. Python 3.9+, standard library only."""
import json
from math import isqrt, gcd, prod
from pathlib import Path
from random import Random
from bisect import bisect_left

rng = Random(45)
def prime(n):
    assert 0 <= n < 2**64
    if n < 2:
        return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0:
            return n==p
    d=n-1
    s=0
    while d%2==0:
        s+=1
        d//=2
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a%n==0:
            continue
        v=pow(a,d,n)
        if v in (1,n-1):
            continue
        for _ in range(s-1):
            v=v*v%n
            if v==n-1:
                break
        else:
            return False
    return True

def candidates(bound):
    return sorted((x**6+y**6,x,y) for y in range(2,bound+1,2)
                  for x in range(0,bound+1,2))
pool=candidates(128)
def represent(n,table):
    for i in range(bisect_left(table,(n,)),len(table)):
        total,x,y=table[i]
        p=total-n
        if prime(p):
            assert p%4==1
            for z in range(isqrt(p//2)+1):
                m=isqrt(p-z*z)
                if z*z+m*m==p:
                    assert 0<=z<=m and x**6+y**6-z*z-m*m==n
                    return dict(n=n,x=x,y=y,p=p,z=z,m=m)
            raise ArithmeticError((n,p))

rows=[]
extended=[]
for n in range(3,10001,4):
    row=represent(n,pool)
    if row is None:
        extended.append(n)
        row=represent(n,candidates(192))
    assert row is not None,n
    rows.append(row)

def factors(n):
    if n==1:
        return []
    if prime(n):
        return [n]
    for p in range(5,10001,2):
        if n%p==0:
            return [p]+factors(n//p)
    for _ in range(12):
        x=y=rng.randrange(1,n)
        c=rng.randrange(1,n)
        for _ in range(50000):
            x=(x*x+c)%n
            y=(y*y+c)%n
            y=(y*y+c)%n
            d=gcd(x-y,n)
            if d==n:
                break
            if d>1:
                return factors(d)+factors(n//d)
    raise ArithmeticError(('rho bound',n))

lifts=[]
for n in range(3,501,4):
    k=6*n
    A=6**6*n**5-1
    fs=factors(A)
    assert prod(fs)==A and all(prime(p) for p in fs)
    for p in sorted(set(fs)):
        assert p>=5 and A%p==0 and (k**6-n)%p==0
        shift=(k**6-n)%(p*p)==0
        y=k+2*p if shift else k
        D=y**6-n
        assert D%4==1 and D%p==0 and D%(p*p)!=0
        lifts.append(dict(n=n,k=k,p=p,shifted=shift,y=y,D_mod_p2=D%(p*p)))
shifted=[r for r in lifts if r['shifted']]
report=dict(representations=dict(domain='3 <= n <= 10000, n = 3 mod 4',
    count=len(rows),extended=extended,maxima={key:max(rows,key=lambda r:r[key])
    for key in ('x','y','p')},examples=rows[:4]+rows[-1:]),
    lift=dict(domain='3 <= n <= 500, n = 3 mod 4',starts=len(set(r['n'] for r in lifts)),
    all_distinct_prime_factors_per_n=True,tests=len(lifts),shift_count=len(shifted),
    shifted=shifted,examples=lifts[:3],largest_p=max(r['p'] for r in lifts)))
print(json.dumps(report))
report['representation_witnesses']=rows
report['factor_checks']=lifts
Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
