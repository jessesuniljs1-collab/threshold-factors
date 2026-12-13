"""Exact all-integer certificates for a chosen symmetric stencil. Run without -O."""
from math import comb,prod
import sys
from functools import lru_cache
comb=lru_cache(maxsize=None)(comb)
if not __debug__: raise RuntimeError('assertions required')
def positive(p,R):
    # Power basis at R, and homogeneous Bernstein numerator on [0,R].
    n=len(p)-1
    u=[a*R**i for i,a in enumerate(p)]
    assert all(sum(u[j]*comb(j,i) for j in range(i,n+1))>0 for i in range(n+1)), 'tail'
    def split(q,d):
        if min(q)>0:return
        assert q[0]>0 and q[-1]>0 and d>0, ('subdivision',d)
        # q_i multiplies X^i Y^(n-i). Substitute X->X, Y->X+2Y
        # or X->2X+Y, Y->Y, respectively.
        def left(v):
            return [sum(v[i]*comb(n-i,j-i) for i in range(j+1))<<(n-j) for j in range(n+1)]
        split(left(q),d-1)
        split(left(q[::-1])[::-1],d-1)
    split([sum(u[i]*comb(n-i,j-i) for i in range(j+1)) for j in range(n+1)],40)
def verify(k,holes,b):
    a=k%2
    r=2*k-2+a+2*len(holes)
    J=[j for j in range(2-a,r+1,2) if j not in holes]
    assert len(J)==k-1+a and all(sum(i>j for i in J)%2==0 for j in holes)
    p=[1]
    for j in J:p=[v-j*j*u for u,v in zip(p+[0],[0]+p)]
    mu=[prod(range(1,2*i+1,2)) for i in range(1-a,k+1)]
    g=[c*m for c,m in zip(p,mu)]
    if holes:positive([i*c for i,c in enumerate(g) if i],k)
    def interval(f,l,h):
        u=v=0
        for c in f[::-1]:
            u=((u*(l if u>=0 else h))>>b)+(c<<b)
            v=-((-v*(h if v>=0 else l))>>b)+(c<<b)
        return u,v
    l,h=0,k<<b
    assert g[0]<0 and interval(g,h,h)[0]>0
    while h-l>1:
        t=(l+h)//2
        v=0
        for c in g[::-1]:v=((v*t)>>b)+(c<<b)
        if v<0:l=t
        else:h=t
    l-=1
    h+=1
    assert 0<l<h<k<<b and interval(g,l,l)[1]<0<interval(g,h,h)[0]
    # q(z)=Q(sqrt(z)), D=x^(1-a)p(x^2)
    d=k-2+a
    lower=[0]*(d+1)
    def add(f,w):
        u,v=interval(w,l,h)
        for i,c in enumerate(f[:d+1]):lower[i]+=c*(u if c>=0 else v)
    if not a:add(p,[c*prod(range(1,2*i+1,2)) for i,c in enumerate(p)])
    for j in J:
        q=[1]
        for c in p[-2:0:-1]:q.append(c+j*j*q[-1])
        q.reverse()
        assert -j*j*q[0]==p[0]
        w=[0]*(1-a)+[c*m for c,m in zip(q,mu)]
        assert interval(w,l,h)[0 if sum(i>j for i in J)%2==0 else 1]*(-1)**sum(i>j for i in J)>0, ('weight',j)
        add([0]*(1-a)+[2*j**(2*a)*c for c in q],w)
    positive(lower,4*r*r)
    print(k,holes,b,'PASS',flush=True)
if __name__=='__main__':
    for arg in sys.argv[1:]:
        k,*holes=map(int,arg.split(','))
        verify(k,holes,5*k+80)


