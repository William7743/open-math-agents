from math import gcd
from pathlib import Path
import json

def probable(n):
    for r in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73):
        if n%r==0:return n==r
    s=(n-1)&-(n-1)
    d=(n-1)//s
    for a in [2,325,9375,28178,450775,9780504,1795265022,3,5,7,11,13,17]:
        if a%n==0:continue
        x=pow(a,d,n)
        if x==1 or x==n-1:continue
        for _ in range(s.bit_length()-2):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True

def pair(m,c):
    x=2**m
    p=x**3+x**2+c**3+c**2-(c+1)*x-c
    return p,(x+c)*(p+1)+1

if __name__=='__main__':
    small=[]
    for m in range(4,49):
        c=3
        while c**3+3 <= (1<<m)+c:
            p,q=pair(m,c)
            if probable(p) and probable(q):
                small.append((m,c,p,q))
                break
            c+=2
    print('small',len(small),small[:4],flush=True)
    out=[]
    for t in range(1,6):
        z=1<<(10*t)
        for i,c in enumerate(range(157,z,462)):
            p,q=pair(30*t,c)
            if probable(p) and probable(q):
                out.append((t,c,p,q));print('screen',t,c,p.bit_length(),q.bit_length(),flush=True);break
            if i>=300000:break
    Path(__file__).with_suffix('.json').write_text(json.dumps(dict(small=small,screened=out),indent=2)+'\n')

