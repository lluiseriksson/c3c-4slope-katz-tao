"""Reconstruct the six-pair finite LP over Q and verify both sides without a solver."""
from fractions import Fraction as F
import json
from functools import lru_cache
from collections import defaultdict
from pathlib import Path
assert __debug__
z=json.loads((Path(__file__).resolve().parent / 'certificates' / 'calibration_c3b_262_143.json').read_text())
def combine(a,b,k=1):return tuple(x+k*y for x,y in zip(a,b))
def reduce(v,m):
 for i,b in m:
  if v[i]:v=combine(v,b,-v[i])
 return v
def add(m,v):
 v=reduce(v,m)
 if not any(v):return m
 i=next(i for i,x in enumerate(v) if x);v=tuple(F(x,v[i]) for x in v)
 return tuple(sorted([(j,combine(b,v,-b[i])) for j,b in m]+[(i,v)]))
def rng(s):
 while s:
  yield (s&-s).bit_length()-1;s&=s-1
zero=(0,)*5
a,b,c,d,e=[tuple(int(i==j) for i in range(5)) for j in range(5)]
vs=[(a,b),(a,c),(d,b),(d,c),(e,combine(combine(a,b),e,-1)),(e,c)]
forms={}
for i,(x,y) in enumerate(vs):
 for name,v in zip('xysd',(x,y,combine(x,y),combine(x,y,-1))):forms[name+str(i)]=v
for j,r in enumerate(z['extra']):
 v=zero
 for u,k in zip(sum(vs,()),r):v=combine(v,u,k)
 forms['e'+str(j)]=v
A=[forms[x] for x in z['atoms']]
def close(m):
 while True:
  old=m
  for x,y in vs:
   if not any(reduce(combine(x,y,-1),m)):m=add(m,x)
  if old==m:return m
@lru_cache(None)
def key(m):return sum(1<<j for j,v in enumerate(A) if not any(reduce(v,m)))
spaces={0:()};lst=[0];ext={}
for i in lst:
 for j,v in enumerate(A):
  m=close(add(spaces[i],v));k=key(m)
  if k not in spaces:spaces[k]=m;lst.append(k)
  assert spaces[k]==m
  ext[i,j]=k
h={int(k):F(v) for k,v in z['primal'].items()}
assert set(h)==set(lst) and h[0]==0
par={k:k for k in lst}
def root(i):
 while par[i]!=i:i=par[i]
 return i
def get(vec):
 m=()
 for v in vec:m=add(m,v)
 m=close(m);assert spaces[key(m)]==m
 return key(m)
def swap(src,dst):
 m=()
 for x,y in zip(src,dst):
  for u,v in zip(vs[x],vs[y]):m=add(m,u+v)
 assert all(i<5 for i,_ in m)
 for i in lst:
  imgs=[]
  for j in rng(i):
   v=reduce(A[j]+zero,m)
   if any(v[:5]):continue
   if any(add((),v[5:])==add((),t) for t in A):imgs.append((A[j],v[5:]))
  else:
   if get([x for x,y in imgs])!=i:continue
   r=get([y for x,y in imgs])
   assert h[i]==h[r]
   par[root(i)]=root(r)
swap([0,1],[1,0])
swap([0,1,2,3],[2,3,0,1])
swap([0,1,4,5],[4,5,0,1])
def coef(row):
 sub=defaultdict(int)
 for v,w in zip(row,[1,1,-1,-1]):sub[root(v)]+=w
 return tuple(sorted((i,x) for i,x in sub.items() if x))
allowed=set()
for i in lst:
 for j in range(len(A)):
  x=ext[i,j]
  assert h[i]<=h[x]
  allowed.add(coef([i,0,x,0]))
  for k in range(j):
   y=ext[i,k];u=ext[x,k]
   assert h[i]+h[u]<=h[x]+h[y]
   allowed.add(coef([i,u,x,y]))
def block(vs1):return get(sum((vs[i] for i in vs1),()))
cis=[]
for o,t,g in [([0],[1],[a]),([0,1],[2,3],[b,c]),([0,1,2,3],[4,5],[combine(a,b),c])]:
 row=[block(o),block(t),block(o+t),get(g)]
 assert sum(h[x] for x in row[:2])==sum(h[x] for x in row[2:]);cis.append(row)
total=defaultdict(F);rhs=0
for w,r in z['inequalities']:
 w=F(w);assert w>=0
 if len(r)==1:
  assert root(r[0]) in [root(get([forms[t+'0']])) for t in 'xys'] and h[r[0]]<=1
  rhs+=w;total[root(r[0])]+=w
 else:
  assert coef(r) in allowed
  for u,t in coef(r):total[u]+=w*t
for w,r in zip(z['eq'],cis):
 for u,t in coef(r):total[u]+=F(w)*t
target=get([forms['d0']])
assert {k:v for k,v in total.items() if v and k}=={root(target):1}
assert h[target]==rhs==F(262,143)
print('Verified',len(lst),'flats',len(set(map(root,lst))),'classes',rhs)
