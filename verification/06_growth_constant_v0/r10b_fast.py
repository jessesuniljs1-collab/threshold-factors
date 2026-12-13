"""Private 10B fmpz port of 9B. Exact checks adapted from r9a_cert. No -O."""
import sys,time
from flint import fmpz
from pathlib import Path
sys.path.insert(0, str(next(Path(__file__).resolve().parents[1].glob('03_*'))))
from r9a_cert import positive
def run(k,H,full=True,edge=None):
    a=k%2
    r=2*k-2+a+2*len(H)
    J=[j for j in range(2-a,r+1,2) if j not in H]
    assert len(J)==k-1+a and all(sum(i>j for i in J)%2==0 for j in H)
    p=[fmpz(1)]
    for j in J:p=[v-j*j*u for u,v in zip(p+[0],[0]+p)]
    m=[fmpz(1)]
    for i in range(k):m.append(m[-1]*(2*i+1))
    mu=m[1-a:]
    g=[c*t for c,t in zip(p,mu)]
    b=5*k+120 if full else 3*k+120
    def val(f,x):
        v=0
        for c in reversed(f):v=((v*x)>>b)+(c<<b)
        return v
    def interval(f,l,h):
        u=v=0
        for c in reversed(f):
            u=((u*(l if u>=0 else h))>>b)+(c<<b)
            v=-((-v*(h if v>=0 else l))>>b)+(c<<b)
        return u,v
    dg=[i*c for i,c in enumerate(g) if i]
    x=int((.72986853515*k+(.26766 if a else -.12873)+.06*len(H))*(1<<40))<<(b-40)
    for _ in range(25):
        dx=(val(g,x)<<b)//val(dg,x)
        x-=dx
        if abs(dx)<4:break
    l,h=x-4,x+4
    assert 0<l<h<k<<b and interval(g,l,l)[1]<0<interval(g,h,h)[0]
    d=k-2+a
    lower=[0]*(d+1)
    def add(f,u,v):
        for i,c in enumerate(f[:d+1]):lower[i]+=c*(u if c>=0 else v)
    if full and not a:add(p,*interval([c*t for c,t in zip(p,m)],l,h))
    powers=[(1<<b,1<<b)]
    for i in range(k):
        u,v=powers[-1]
        powers.append(((u*l)>>b,-((-v*h)>>b)))
    weights=[(t*u,t*v) for t,(u,v) in zip(mu,powers[1-a:])]
    bad=[]
    for count,j in enumerate(reversed(J)):
        if not full and count>=18:break
        q=[fmpz(1)]
        for c in p[-2:0:-1]:q.append(c+j*j*q[-1])
        q.reverse()
        assert -j*j*q[0]==p[0]
        if full:
            u=v=0
            for c,(s,t) in zip(q,weights):
                u+=c*(s if c>0 else t)
                v+=c*(t if c>0 else s)
        else:
            u,v=interval([0]*(1-a)+[c*t for c,t in zip(q,mu)],l,h)
        assert u*v>0
        if edge is not None and count<6:
            from math import log,exp,pi,prod
            den=j**(2*(1-a))*prod(j*j-i*i for i in J if i!=j)
            V=l/(1<<b)
            ratio=exp(log(abs(u))-b*log(2)-log(abs(den))+j*j/(2*V)+.5*log(2*pi*V)-log(4))
            edge.append((j,ratio if u*den>0 else -ratio))
        if (u<0)!=bool(count%2):bad.append(j)
        if full:add([0]*(1-a)+[2*j**(2*a)*c for c in q],u,v)
    if full and not bad:positive(lower,4*r*r)
    return (int(l)*10**24)>>b,bad,int(h)*10**24>>b
if __name__=='__main__':
    for arg in sys.argv[1:]:
        k,*o=map(int,arg.split(','))
        t=time.time()
        print(k,run(k,[2*k+k%2+i for i in o],True),time.time()-t,flush=True)




