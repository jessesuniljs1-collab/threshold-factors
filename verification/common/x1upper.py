"""Construction of certificates excluding a fixed radius for every positive pole."""
from x1lp import *
import json,sys,time
from math import isqrt

def tryone(s,R,y,p):
    # separation on E(K)=R with cost E K^2. use t to vary the tangent
    b=100000000
    center=R+F(1,2)
    l=F(R+1,2)
    h=10*R
    t=center
    n=0
    trials=0
    target=F(1,4)
    prev=None
    while True:
        g,p,it,(Z,M,Q)=optimize(s-1,y,t,p)
        n+=it
        trials+=1
        g=min(g,t*t)
        if g>R+(R-t)**2:
            v=g-t+F(1,4)
            delta=F(isqrt((v.numerator*b*b)//v.denominator),b)
            u=max(R/4,t-F(1,2)-delta)
            if u<=R-target:return u,p,t,n,trials
            if prev is None or prev[0]>u:prev=u,p,t
        for r in (R,R-target):
            if F(M,Z)==r:
                if g<=r+(r-t)**2:l=h
                continue
            x=F(Q-(r*r+r)*Z,2*(M-r*Z))
            if F(M,Z)>r:h=min(h,x)
            else:l=max(l,x)
        if h-l<F(2,b) or trials>=28:
            if prev and R-prev[0]>target/8: return *prev,n,trials
            target/=8
            if target<F(1,100000) or trials>=28:break
            l=F(R+1,2)
            h=10*R
            t=center
            continue
        t=F(round(min(l+1,max(h-1,(l+h)/2))*b),b) if h>=center else F(round(max(h-1,(l+h)/2)*b),b)
    if prev:return *prev,n,trials
    return None,p,t,n,trials

def cover(s,R,verbose=False):
    D=10**7
    y=F(R/s-1,2)
    assert R>=12
    out=[]
    p=None
    calls=steps=0
    while y<=10*s:
        u,p,t,n,k=tryone(s,R,y,p)
        calls+=n
        steps+=k
        if u is None or u>=R:
            if verbose:print("gap",s,R,float(y),float(t),p,len(out))
            return False,y,p,t
        if verbose and (k>1 or len(out)%20==0):print(len(out),float(y),float(t),float(R-u),n,k,flush=True)
        y2=F((D*y*R)//u-1,D)
        if y2<=y: return False,y,p,t
        out.append([y2.numerator,y2.denominator,t.numerator,t.denominator,p])
        y=y2
    return True,out,calls,steps

def lower(x):
    roots,num,den=x
    z,m,q=sums(F(num,den),roots)
    return F(q-m,m)
if __name__=="__main__":
    inp=dict(json.loads(l) for l in open("x1lower.jsonl"))
    for s in map(int,sys.argv[1:]):
        st=time.perf_counter()
        r=lower(inp[s])
        for gap in (5,20,50,100,200):
            R=F(int(100*r)+gap,100)
            res=cover(s,R)
            print("result",s,float(r),float(R),res[0], [len(res[1]),res[2],res[3]] if res[0] else float(res[1]),time.perf_counter()-st,flush=True)
            if res[0]:break
