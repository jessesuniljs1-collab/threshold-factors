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
    # Rescale homogeneous coefficients by i!(n-i)! for de Casteljau.
    from math import factorial
    def split(q,d):
        if min(q)>0:return
        assert q[0]>0 and q[-1]>0 and d>0, ('subdivision',d)
        left=[];right=[]
        for i in range(n,-1,-1):
            left.append(q[0]<<i)
            right.append(q[-1]<<i)
            q=[x+y for x,y in zip(q,q[1:])]
        split(left,d-1)
        split(right[::-1],d-1)
    split([sum(u[i]*comb(n-i,j-i) for i in range(j+1))*factorial(j)*factorial(n-j) for j in range(n+1)],40)
def verify(k,holes,b,probe=False,bracket_only=False):
    a=k%2
    r=2*k-2+a+2*len(holes)
    J=[j for j in range(2-a,r+1,2) if j not in holes]
    assert len(J)==k-1+a and all(sum(i>j for i in J)%2==0 for j in holes)
    p=[1]
    for j in J:p=[v-j*j*u for u,v in zip(p+[0],[0]+p)]
    mu=[prod(range(1,2*i+1,2)) for i in range(1-a,k+1)]
    g=[c*m for c,m in zip(p,mu)]

    def interval(f,l,h):
        u=v=0
        for c in f[::-1]:
            u=((u*(l if u>=0 else h))>>b)+(c<<b)
            v=-((-v*(h if v>=0 else l))>>b)+(c<<b)
        return u,v
    # An untrusted Newton proposal. Only endpoint signs needed by 8A section 8.
    t=((730*k+268*a-129*(1-a)+120)<<b)//1000
    for _ in range(20):
        v=u=0
        for c in g[::-1]:
            u=((u*t)>>b)+v
            v=((v*t)>>b)+(c<<b)
        step=(v<<b)//u
        t-=step
        if abs(step)<=1:break
    l,h=t-3,t+3
    assert 0<l<h<k<<b and interval(g,l,l)[1]<0<interval(g,h,h)[0], 'bracket'
    if k>=151:assert 5*h < (4*k)<<b
    if bracket_only:return
    # q(z)=Q(sqrt(z)), D=x^(1-a)p(x^2)
    d=k-2+a
    lower=[0]*(d+1)
    def add(f,w):
        u,v=interval(w,l,h)
        for i,c in enumerate(f[:d+1]):lower[i]+=c*(u if c>=0 else v)
    if not a:add(p,[c*prod(range(1,2*i+1,2)) for i,c in enumerate(p)])
    for j in reversed(J):
        q=[1]
        for c in p[-2:0:-1]:q.append(c+j*j*q[-1])
        q.reverse()
        assert -j*j*q[0]==p[0]
        w=[0]*(1-a)+[c*m for c,m in zip(q,mu)]

        u,v=interval(w,l,h)
        assert (u if sum(i>j for i in J)%2==0 else -v)>0, ('weight',j)
        if probe and j<=r-26:return
        for i,c in enumerate(q[:d+a]):
            lower[i+1-a]+=2*j**(2*a)*c*(u if c>=0 else v)
    positive(lower,4*r*r)
    print(k,holes,b,'PASS',flush=True)
if __name__=='__main__':
    for arg in sys.argv[1:]:
        k,*holes=map(int,arg.split(','))
        verify(k,holes,5*k+80)




