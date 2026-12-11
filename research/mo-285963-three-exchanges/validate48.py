from itertools import combinations,product
from pathlib import Path
import json
data=json.loads(Path('tests48.json').read_bytes())
f=data['sat']['4']['f']
assert sorted(f)==list(range(1,16))
bad={i|(t<<4) for i,t in enumerate(f,1)}
faces={}
for cols in combinations(range(8),4):
 mask=sum(1<<i for i in cols)
 for fixed in range(256):
  if mask&fixed:continue
  face=frozenset(fixed|sum(v<<i for v,i in zip(bits,cols)) for bits in product([0,1],repeat=4))
  if face.isdisjoint(bad):faces[mask,fixed]=face
start=240,0
end=15,0
d={start:0}
for p in range(len(faces)):
 todo={v for k,m in d.items() if m==p for v in faces if v not in d and len(faces[k]&faces[v])==8}
 if not todo:break
 d.update(dict.fromkeys(todo,p+1))
assert len(d)==len(faces)==258 and d[end]==6
assert [a for a in faces if a[0]==15]==[end]
path=list(map(tuple,data['bfs4']['path']))
assert path[0]==start and path[-1]==end and len(path)==7
assert all(len(faces[u]&faces[v])==8 for u,v in zip(path,path[1:]))
print('verified by vertex intersections',len(faces),len(d),d[end],f)

