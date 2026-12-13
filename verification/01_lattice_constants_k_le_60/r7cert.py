"""Exact certificate. Run without -O."""
from fractions import Fraction as F
from math import comb, prod
assert __debug__
def multiply(p,a):
    return [u-a*v for u,v in zip([0]+p,p+[0])]
def expect(p):
    return [p[i]*prod(range(1,i,2)) for i in range(0,len(p),2)]
def value(p,x):
    y=0
    for a in reversed(p): y=y*x+a
    return y
def positive(p,R):
    # Check on [0,R] by subdivision and on [R,infinity) by translation.
    n=len(p)-1
    def shift(a):
        return [sum(p[j]*comb(j,i)*a**(j-i) for j in range(i,n+1)) for i in range(n+1)]
    assert min(shift(R))>0
    def check(a,b,d):
        q=shift(a)
        if all(sum(q[i]*(b-a)**i*comb(n-i,h-i) for i in range(h+1))>0 for h in range(n+1)):return
        assert d and q[0]>0
        m=(a+b)/2
        check(a,m,d-1)
        check(m,b,d-1)
    check(F(0),F(R),30)
def verify(k):
    r=2*k-2+k%2
    J=range(-r,r+1,2)
    D=[1]
    for j in J:D=multiply(D,j)
    G=expect(D if k%2 else [0]+D)
    g=G if k%2 else G[1:]
    positive([i*g[i] for i in range(1,len(g))],k)
    l,h=F(0),F(k)
    assert value(g,l)<0<value(g,h)
    for _ in range(160):
        m=(l+h)/2
        if value(g,m)<0:l=m
        else:h=m
    d=len(J)-1-k
    Q=[[0]*k for _ in range(len(J))]
    for j in J:
        p=[1]
        for t in J:
            if t!=j:p=multiply(p,t)
        for i,a in enumerate(p):
            for u,b in enumerate(expect(p)):Q[i][u]+=a*b
    for i,p in enumerate(Q):
        if i%2:assert not any(p)
        if i>2*d and any(p):assert p==G[1:] and G[0]==0
    lower=[sum(a*(l if a>=0 else h)**i for i,a in enumerate(p)) for p in Q[:2*d+1:2]]
    positive(lower,4*r*r)
    z=int(l*10**12)
    assert z<F(10**12)*l<F(10**12)*h<z+1
    print(k,z,G,flush=True)
for k in range(2,13):verify(k)
