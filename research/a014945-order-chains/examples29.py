"""Independent integer checks for the A014945 order-chain and lcm formulas."""
from functools import reduce
from math import gcd, isqrt, lcm
from pathlib import Path
import json

def factor(n):
    out={}
    p=2
    while p*p<=n:
        while n%p==0:
            out[p]=out.get(p,0)+1
            n//=p
        p=3 if p==2 else p+2
    if n>1:out[n]=1
    return out
def order4(n):
    if n==1:return 1
    assert n%2
    order=n
    for p in factor(n):order=order//p*(p-1)
    for p in factor(order):
        while order%p==0 and pow(4,order//p,n)==1:order//=p
    return order
def chain(n):
    terms=[n]
    while terms[-1]>1 and terms[-1]%2:terms.append(order4(terms[-1]))
    assert len(terms)<=n.bit_length()
    return terms
def run():
    base=Path(__file__).resolve().parent
    limit=3000
    sums=[k for k in range(1,limit+1) if pow(4,k,k)==1%k]
    for n in range(1,limit+1):
        t=chain(n)
        witness=next((k for k in sums if k%n==0),None)
        if t[-1]==1:
            least=lcm(*t)
            assert least%n==0 and pow(4,least,least)==1%least
            assert (least if least<=limit else None)==witness
        else:assert witness is None
    phis={}
    for d in range(1,401):
        product=1
        for e in range(1,d):
            if d%e==0:product*=phis[e]
        phis[d],r=divmod(2**d-1,product)
        assert not r
    for n in range(1,201):
        f=4**n-1
        assert f//gcd(n,f)==lcm(*(v for d,v in phis.items() if (2*n)%d==0))
    info={'admissible_exponents_through_146':[k for k in sums if k<=146],
          'cross_checked_membership_and_minimality_through':limit,
          'cross_checked_normalized_lcm_through':200,
          'examples':{n:chain(n) for n in [7,19,35,73,1093,3511]}}
    (base/'examples29.json').write_text(json.dumps(info,indent=2))
    print(info)
if __name__=='__main__':run()
