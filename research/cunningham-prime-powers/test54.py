"""Small exact checks. Trial division for all reported witnesses."""
from math import isqrt
import json

def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n)+1))

def power(n):
    if n < 2:
        return False
    for p in range(2, isqrt(n)+1):
        if n % p == 0:
            while n % p == 0:
                n //= p
            return n == 1
    return True

def test():
    values=[n for n in range(5,100000,6) if power(n) and power(2*n+1)]
    assert all(prime(2*n+1) for n in values)
    result={'pairs_under_100000':len(values),'proper_power_starts':[n for n in values if not prime(n)],'examples':[]}
    small=[p for p in range(2,300) if prime(p)]
    for r in [1,2,3]:
        L=2**r
        M=2**L+1
        A,D=6*M,(5*M-3)//2
        stop=2000000
        candidates=bytearray([1])*stop
        for p in small:
            for v in range(p):
                a=(A*v+D)%p
                for i in range(L+1):
                    if not a:
                        offset=v if A*v+D>p else v+p
                        candidates[offset::p]=bytes(len(range(offset,stop,p)))
                        break
                    a=(2*a+1)%p
        for u,flag in enumerate(candidates):
            if not flag:continue
            n=A*u+D
            terms=[(n+1)*2**i-1 for i in range(L+1)]
            if all(prime(x) for x in terms):
                assert terms[1]==M*(12*u+5)-2
                result['examples'].append(dict(r=r,u=u,t=12*u+4,terms=terms))
                break
        else:result['examples'].append(dict(r=r,none_found_below=stop))
    print(result)
    with open('test54.json','w') as f:json.dump(result,f,indent=2)
if __name__=='__main__':test()

