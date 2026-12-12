"""Finite audit of the single-fiber obstruction. All subspaces are tested, including dense readings."""
from itertools import combinations,product

def norm(v,p=0):
    if p:
        a=next((x for x in v if x%p),1)
        return tuple(x*pow(a,-1,p)%p for x in v)
    d=gcd(*v) or 1
    if next((x for x in v if x),0)<0:d=-d
    return tuple(x//d for x in v)

def red(v,M,p=0):
    for i,r in M:
        if v[i]:
            a,b=r[i],v[i]
            v=norm(tuple(a*x-b*y for x,y in zip(v,r)),p)
    return v

def add(M,v):
    return M+[(next(i for i,x in enumerate(v) if x),v)]

def bits(m):
    while m:
        x=m&-m
        yield x.bit_length()-1
        m-=x

def check(p=5,m=3):
    n=m+1
    vec=list(dict.fromkeys(norm(x,p) for x in product(range(p),repeat=n) if any(x)))
    axes=[tuple(int(i==j) for i in range(n)) for j in range(n)]
    def line(i,t):return (t,)+axes[i][1:]
    def mask(M):
        return sum(1<<j for j,v in enumerate(vec) if not any(red(v,M,p)))
    def span(vs):
        M=[]
        for v in vs:
            v=red(v,M,p)
            if any(v):M=add(M,v)
        return mask(M)
    spaces=[0]
    ranks={0:0}
    bases={0:[]}
    joins={}
    for s in spaces:
        if ranks[s]==n:continue
        M=bases[s]
        cols={}
        for i,v in enumerate(vec):
            if s>>i&1:continue
            u=red(v,M,p)
            cols[u]=cols.get(u,0)|(1<<i)
        for u,extra in cols.items():
            t=s|extra
            for i in bits(extra):joins[s,i]=t
            if t not in ranks:
                ranks[t]=ranks[s]+1
                bases[t]=add(M,u)
                spaces.append(t)
    def join(s,t):
        while t&~s:
            s=joins[s,next(bits(t&~s))]
        return s
    def rk(s):
        return ranks[s]
    # All four cheap directions are distinct and D is the fifth when p >= 5.
    cheap=(0,1,2) if p>=5 else (0,1)
    extra=set(range(p))-set(cheap)
    bad=sum(1<<vec.index(norm(line(i,t),p)) for i in range(1,n) for t in extra)
    g=span([axes[0]])
    centers={}
    for a in range(n):
        for S in combinations(range(1,n),a):
            centers[span([axes[i] for i in (0,)+S])]=(4+3*a,5)
            if a<=3:
                for ts in product(cheap,repeat=a):
                    centers[span(line(i,t) for i,t in zip(S,ts))]=(4*a,6)
    for i,j,k in combinations(range(1,n),3):
        for a,b in product(range(1,p),repeat=2):
            for c,d in product(range(p),repeat=2):
                v=[tuple((x+a*y)%p for x,y in zip(line(i,c),axes[k])),
                   tuple((x+b*y)%p for x,y in zip(line(j,d),axes[k]))]
                centers[span(v)]=(11,6)
                for q in set(range(1,n))-{i,j,k}:
                    for t in cheap:centers[span(v+[line(q,t)])]=(15,6)
    h={}
    for s in spaces:
        h[s]=min(weight+rate*(rk(s)-rk(s&t)) for t,(weight,rate) in centers.items()
                 if rate==5 or not s&(g|bad))
    assert h[0]==0 and h[g]==4 and h[spaces[-1]]==3*m+4
    for i in range(1,n):
        for t in range(p):
            assert h[span([line(i,t)])]==(4 if t in cheap else 7)
    for s in spaces:
        if s&bad:assert h[s]==h[join(s,g)]
        # Evaluate the one-block expression independently for every separator-containing subspace.
        if s&g:assert h[s]==min(w+5*(rk(s)-rk(s&t)) for t,(w,r) in centers.items() if r==5)
        for t in spaces:
            z=join(s,t)
            if h[z]<max(h[s],h[t]) or h[s]+h[t]<h[s&t]+h[z]:
                raise ValueError([ (bases[v],h[v]) for v in (s,t,s&t,z) ])
    print('PASS  p=%d  copies=%d  centers=%d  spaces=%d  ordered pairs=%d'%(p,m,len(centers),len(spaces),len(spaces)**2),flush=True)
if __name__=='__main__':
    check(5,2)
    check(5,3)
    check(7,3)
    check(3,4)
