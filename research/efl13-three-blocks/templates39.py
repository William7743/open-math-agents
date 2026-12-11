from itertools import combinations_with_replacement,combinations
from pathlib import Path
from functools import lru_cache
import json
V=range(13)
@lru_cache(None)
def candidates(size):
 out=[]
 for t in range(13):
  pairs=[(u,(t-u)%13) for u in V if u<(t-u)%13]
  for g in combinations(pairs,size//2):
   a=frozenset([v for e in g for v in e]+([7*t%13] if size%2 else []))
   out.append((a,t))
 return out
def witness(a,b,c,common):
 for A,i in candidates(a):
  if i!=0:continue
  for B,j in candidates(b):
   if not j or len(A&B)!=1:continue
   for C,k in candidates(c):
    if k==0 or k==j:continue
    if len(B&C)==len(A&C)==1 and len(A&B&C)==common:
     return [sorted(A),sorted(B),sorted(C),i,j,k]
if __name__=='__main__':
 rows=[]
 for common in (0,1):
  for a,b,c in combinations_with_replacement(range(3,11),3):
   if a+b+c>16-common:continue
   w=witness(a,b,c,common)
   if not w:print('no symmetric template',a,b,c,common,flush=True)
   rows.append([a,b,c,common,w])
 print(len(rows),'patterns',sum(bool(r[-1]) for r in rows),'covered')
 Path('templates39.json').write_text(json.dumps(rows))

