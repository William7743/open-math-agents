from math import isqrt
from functools import lru_cache
import json
N=3000000
spf=list(range(N+1))
for p in range(2,isqrt(N)+1):
 if spf[p]==p:
  for i in range(p*p,N+1,p):
   if spf[i]==i:spf[i]=p
def fac(n):
 while n>1:
  p=spf[n];yield p
  while n%p==0:n//=p
@lru_cache(None)
def bad(p):
 if p==3:return (3,)
 for r in fac(p-1):
  b=bad(r)
  if b:return (p,)+b
 return ()
def tree(p):
 yield p
 for r in fac(p-1):yield from tree(r)
def branch(l,limit):
 starts=sorted(set(tree(l)))
 for k in range(1,(limit-1)//(2*l)+1):
  r=2*k*l+1
  if spf[r]!=r or not bad(r):continue
  for p in starts:
   if pow(p,l,r)==1:return (p,)+bad(r)
 return ()
if __name__=='__main__':
 out={}
 for l in range(5,100001,2):
  if spf[l]==l and not bad(l):out[l]=branch(l,N)
 for t in [100,1000,10000,100000]:
  print(t,'eligible',sum(l<=t for l in out),'not excluded',[l for l in out if l<=t and not out[l]][:20])
 print(list(out.items())[:32])
 with open('sieve52.json','w') as f:json.dump(out,f)

