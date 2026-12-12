"""Finite integer certificate of an infinite-reading obstruction. No search engine required."""
from itertools import product,combinations
from math import gcd
from collections import Counter
import ctypes
import numpy as np
from pathlib import Path
import sys
def verify(J,M,h,ing=True):
 n=len(h);I=np.arange(n)
 assert h[0]==0 and max(h)<=100
 assert np.array_equal(J[0],I) and np.array_equal(J,J.T) and np.array_equal(M,M.T)
 assert np.all(h[J]>=h[:,None])
 assert np.all(h[:,None]+h[None,:]>=h[J]+h[M])
 if not ing:return
 arrays=[np.ascontiguousarray(t,dtype=d) for t,d in [(J,np.int32),(M,np.int32),(h,np.int64)]]
 assert all(u.shape==(n,n) and u.min()>=0 and u.max()<n for u in arrays[:2])
 lib=ctypes.CDLL(str(Path(__file__).with_name('exhaustive.so').resolve()))
 row=(ctypes.c_int*4)()
 count=lib.check(n,*(ctypes.c_void_p(a.ctypes.data) for a in arrays),1,row)
 assert not count,tuple(row)
def cross(x,y):return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))
def norm(x):
 g=gcd(*x)
 if not g:return x
 if next(i for i in x if i)<0:g=-g
 return tuple(i//g for i in x)
def dot(a,b):return sum(i*j for i,j in zip(a,b))
def core():
 # g, e, f. Represent closed subspaces by all planes containing them.
 normals=[(0,0,1),(0,1,0)]+[(1,-a,-b) for a,b in product(range(-1,2),repeat=2)]+[(0,1,1),(0,1,-1)]
 def key(v):return sum(1<<j for j,x in enumerate(normals) if dot(x,v)==0)
 points={norm(cross(a,b)) for a,b in combinations(normals,2)}
 gridmask=sum(1<<j for j in range(2,11))
 weights={0:10,key((0,0,0)):0}
 for i in range(13):weights[1<<i]=7 if i<2 else 8 if i<11 else 9
 for p in points:
  u=key(p);r=(u&gridmask).bit_count()
  weights[u]=4 if u&3 else 5 if r==3 else 6 if r==2 else 7
 keys=sorted(weights,reverse=True);ix={x:i for i,x in enumerate(keys)}
 def meet(x,y):
  mask=x|y
  return max(ix[w] for w in keys if (w&mask)==mask)
 J=np.array([[ix[x&y] for x in keys] for y in keys])
 M=np.array([[meet(x,y) for x in keys] for y in keys])
 h=np.array([weights[x] for x in keys])
 assert len(h)==40 and Counter(h.tolist())=={0:1,4:7,5:2,6:12,7:6,8:9,9:2,10:1}
 verify(J,M,h)
 def point(v):return ix[key(v)]
 return J,M,h,point
def glue(data,v):
 j,m,h,point=data;n=len(h)
 k=point(v);K=j[k]
 a,b=np.indices((n,n))
 raw=h[a]+h[b];sat=h[K[a]]+h[K[b]]-h[k]
 carry=raw>=sat
 # index of closure under passing K between pages, then under numerical ties
 images=np.where(carry,K[a]*n+K[b],a*n+b)
 pairs,inv=np.unique(images.ravel(),return_inverse=True)
 ids=inv.reshape(n,n);p=pairs//n;q=pairs%n
 assert np.array_equal(ids[p,q],np.arange(len(p)))
 H=np.minimum(raw,sat)[p,q]
 assert np.array_equal(H[ids],np.minimum(raw,sat))
 assert np.array_equal(H[ids[:,0]],h)
 assert H.max()==20-h[k]
 U=ids[j[p[:,None],p],j[q[:,None],q]]
 V=ids[m[p[:,None],p],m[q[:,None],q]]
 # Verify that rounding is an extensive, order-preserving closure on the product.
 assert np.all(j[a,images//n]==images//n) and np.all(j[b,images%n]==images%n)
 for x,y in zip(*np.where(j==b)):
  assert np.all(j[images[x]//n,images[y]//n]==images[y]//n)
  assert np.all(j[images[x]%n,images[y]%n]==images[y]%n)
 assert np.array_equal(images,images.T%n*n+images.T//n)
 assert np.array_equal(images[m[p[:,None],p],m[q[:,None],q]],m[p[:,None],p]*n+m[q[:,None],q])
 print('glue',v,'rank',h[k],'classes',len(H),'total',max(H),flush=True)
 verify(U,V,H)
 print('PASS',v,'quadruples',len(H)**4,flush=True)
if __name__=='__main__':
 assert __debug__
 d=core();print('PASS single page',len(d[2]),flush=True)
 choices={'P':(1,1,0),'X':(-1,1,-2),'S':(1,1,1),'Z':(0,1,1),'E':(0,1,0),'G':(1,0,0),'F':(2,1,-2)}
 for name in sys.argv[1:] or ['X','S']:glue(d,choices[name])
