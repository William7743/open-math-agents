from pathlib import Path
from math import factorial,isqrt,log
import json
p=Path(__file__).resolve().parent
N=128
primes=[v for v in range(2,N+1) if all(v%t for t in range(2,isqrt(v)+1))]
def digitsum(p,n):
 s=0
 while n:n,r=divmod(n,p);s+=r
 return s
weight={q:[n-digitsum(q,n) for n in range(N+1)] for q in primes}
fact=[factorial(n) for n in range(N+1)]
excess=[0,0];cases=0
for n in range(2,N+1):
 best=0
 for a in range(n+1):
  for b in range(a,n+1):
   exact=fact[n]%(fact[a]*fact[b])==0
   digit=all(row[a]+row[b]<=row[n] for q,row in weight.items() if q<=n)
   assert exact==digit,(a,b,n)
   cases+=1
   if digit:best=max(best,a+b-n)
 excess.append(best)
out=[]
for x in (16,32,64,128):
 for q in (2,4,8):
  def valid(t,n):
   b=2**(q*excess[n])
   return n**t<=b<n**(t+2)
  hi=max((q*excess[n] for n in range(2,x+1)),default=0)
  bad,t=min((sum(not valid(t,n) for n in range(2,x+1)),t) for t in range(hi+1))
  us=[excess[n]/log(n) for n in range(2,x+1)];mu=sum(us)/x
  out.append(dict(x=x,q=q,t=t,exceptions=bad,q_times_exceptions=q*bad,variance=sum((v-mu)**2 for v in us)/x))
(p/'samples.json').write_text(json.dumps(dict(k=2,tuples_checked=cases,excess=excess[2:],windows=out),indent=2))
print('checked',cases,'triples;',[(a['q'],a['t'],a['exceptions']) for a in out if a['x']==128])

