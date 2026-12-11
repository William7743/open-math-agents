from math import isqrt,lcm
from functools import lru_cache
from pathlib import Path
import json
@lru_cache(None)
def prime(p):
 return p>=2 and all(p%i for i in range(2,isqrt(p)+1))
@lru_cache(None)
def local(p,r):
 if not (2<=r<p-1 and r%2==0 and prime(p)):return False
 s=0
 for b in range(1,p):
  t=pow(b,r,p)
  if s==t:return False
  s=(s+t)%p
 return sum(pow(i,r-1,p) for i in range(1,p//2+1))%p!=0
def run(n,D):
 E=lcm(n,D)
 for v in range(1,241):
  M=E*v
  ps=[p for p in primes if M%(p-1)==0 and (D%(p-1)!=0)]
  used={}
  for t in range(D,M,D):
   if not t%n:continue
   p=next((p for p in ps if local(p,t%(p-1))),None)
   if not p:break
   used[t]=[p,t%(p-1)]
  else:
   print(n, 'multiplier',v,'cases',len(used),'largest prime',max(p for p,r in used.values()),flush=True)
   return dict(n=n,D=D,M=M,witnesses=used)
 print('no cover found',n,flush=True)
primes=[p for p in range(3,60001,2) if prime(p)]
if __name__=='__main__':
 rows=[]
 D=120
 for n in range(7,101):
  if D % n == 0:continue
  w=run(n,D)
  if not w:break
  rows.append(w)
  D=lcm(D,n)
 Path(__file__).with_suffix('.json').write_text(json.dumps(rows,indent=1)+'\n')

