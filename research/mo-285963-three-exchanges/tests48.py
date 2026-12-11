import random,json,time,itertools,sys
from functools import lru_cache
from pathlib import Path
p=Path(__file__).with_suffix('.json')
seed=488234
rng=random.Random(seed)
out={'seed':seed,'samples':{},'sat':{}}
def save():
 p.write_text(json.dumps(out,indent=2))
def reach(f,r):
 n=(1<<r)-1
 @lru_cache(None)
 def paths(i,j,y):
  if not i:return True
  x=i
  while x:
   if (f[x]^y)&j==0:return False
   x=(x-1)&i
  a=i
  while a:
   b=j
   while b:
    jj=j^(b&-b)
    if paths(i^(a&-a),jj,y&jj):return True
    b&=b-1
   a&=a-1
  return False
 return [y for y in range(n+1) if y not in f[1:] and paths(n,n,y)]
def direct(f,r):
 n=(1<<r)-1
 current={(0,0,0)}
 sizes=[]
 for k in range(r):
  new=set()
  for i,j,y in current:
   for a in range(r):
    if i>>a&1:continue
    ii=i|1<<a
    for b in range(r):
     if j>>b&1:continue
     jj=j|1<<b
     for yy in (y,y|1<<b):
      if all((f[x]^yy)&jj for x in range(1,n+1) if x&ii==x):new.add((ii,jj,yy))
  current=new
  sizes.append(len(new))
 return sorted(y for i,j,y in current),sizes
def check(f,r,d):
 ys=reach(f,r)
 if len(ys)<d['min']:
  other,sizes=direct(f,r)
  assert ys==other
  d.update(min=len(ys),f=f[1:],endpoints=ys,direct_layer_sizes=sizes)
 d['count']+=1
 return not ys
for r in (3,4,5):
 n=(1<<r)-1
 for kind in ('permutation','general'):
  d=out['samples'][str(r)+'_'+kind]={'min':n+1,'count':0}
  for t in range(2500):
   f=[None]+(rng.sample(range(1,n+1),n) if kind=='permutation' else rng.choices(range(n+1),k=n))
   if check(f,r,d):break
  save()
  print(r,kind,d,flush=True)
from pysat.solvers import Solver
from pysat.formula import IDPool
def sat(r):
 n=(1<<r)-1
 v=IDPool().id
 xs=range(1,n+1)
 with Solver(name='cadical195') as s:
  add=s.add_clause
  for x in xs:
   add([v(('f',x,y)) for y in xs])
   for y,z in itertools.combinations(xs,2):add([-v(('f',x,y)),-v(('f',x,z))])
  for y in xs:
   add([v(('f',x,y)) for x in xs])
  for i in xs:
   for j in xs:
    if i.bit_count()!=j.bit_count():continue
    fail=v((i,j))
    illegal=[v(('f',x,y)) for x in xs if x&i==x for y in xs if y&j==0]
    for a in range(r):
     if i>>a&1:
      for b in range(r):
       if j>>b&1:add([-fail]+illegal+([v((i^1<<a,j^1<<b))] if i.bit_count()>1 else []))
  add([v((n,n))])
  for k in ([1] if r==4 else []):
   for y in xs:
    if y.bit_count()!=k:add([-v(('f',1,y))])
    elif y!=(1<<k)-1:add([-v(('f',1,y))])
   break
  print('model built',r,flush=True)
  if not s.solve():return {'status':'UNSAT' if r==3 else 'UNSAT f(1)=1 only'}
  model=set(s.get_model())
  f=[None]+[next(y for y in xs if v(('f',x,y)) in model) for x in xs]
  d={'min':n+1,'count':0}
  assert check(f,r,d)
  return d
for r in (3,4):
 out['sat'][r]=sat(r)
 save()
f=[0]+out['sat'][4]['f']
d=out['product5']={'min':32,'count':0}
assert check(f+[16+x for x in f],5,d)
from collections import deque
def bfs(f):
 obstacles=[x+(f[x]<<4) for x in range(1,16)]
 nodes=[(a,b) for a in range(256) if a.bit_count()==4 for b in range(256) if not a&b and all((x^b)&(255^a) for x in obstacles)]
 start=(240,0)
 assert start in nodes
 q=deque([start])
 pred={start:None}
 goal=None
 while q:
  a,b=q.popleft()
  if a==15 and goal is None:goal=(a,b)
  for c,d in nodes:
   if (a^c).bit_count()==2 and not (b^d)&(255^(a|c)) and (c,d) not in pred:
    q.append((c,d))
    pred[c,d]=a,b
 path=[]
 while goal is not None:
  path.append(goal)
  goal=pred[goal]
 return dict(format='[free mask, fixed value]',legal_nodes=len(nodes),component=len(pred),reachable=bool(path),shortest=len(path)-1 if path else None,path=path[::-1])
out['bfs4']=bfs(f)
print(out['bfs4'])
save()

