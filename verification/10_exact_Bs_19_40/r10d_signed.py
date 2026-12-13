"""Exclude shifted targets via exact thinning and quadratic duals."""
from x1lp import optimize,F
from x1verify import geom,dot,monic
from math import prod
from pathlib import Path
import json,sys
assert __debug__
def check(n,y,t,I):
    assert len(set(I))==len(I)==n-1 and all(type(i)==int and i>0 for i in I)
    m=geom(y,n+1)
    a,b=t.numerator,t.denominator
    cost=[b*b*m[j+2]-2*a*b*m[j+1]+a*a*m[j] for j in range(n)]
    w=monic(I)
    A,B=dot(w,cost),dot(w,m)
    assert B
    lam=[(x*B-A*z)*(1 if B>0 else -1) for x,z in zip(cost,m)]
    assert dot(w,lam)==0
    for i in I:
        assert dot(monic([k for k in I if k!=i]),lam)*prod(i-k for k in I if k!=i)>=0
    return min(t*t,F(A,B*b*b))
def run(s,n,R):
    T=R-(s-n)
    assert T>n and T*T>=2*R and 2*T>=R
    y=(T/n-1)/2
    count=0
    p=None
    while y<50*n:
        best=0
        for j in range(50):
            t=T+F(j,2)
            g,p,*_=optimize(n-1,y,t,p)
            g=min(g,t*t)
            if g<=R+(T-t)**2:continue
            # thinning variance <= R
            v=F(1)
            while g<=R+(T-t-T*v/(1+v))**2:v/=2
            if v>best:best=v;row=t,p
            if j>=4 and v<best:break
        if not best:raise ValueError(s,n,float(y),count)
        t,I=row
        g=check(n,y,t,I)
        z=y*(1+best)
        assert min(g-R-(x-t)**2 for x in (T*y/z,T))>0,(s,n,y,t,g,best)
        y=z;count+=1
    return count
if __name__=='__main__':
    vals={s:F(2*s) for s in range(2,6)}
    for line in Path(__file__).with_name('r8d_run.txt').read_text(encoding='utf-16').splitlines():
        if line.startswith('['):
            s,r,*_=json.loads(line)
            vals[s]=F(int(F(r)*1000),1000)
    for s in map(int,sys.argv[1:]):
        for n in range(s-1,0,-1):
            try:print(s,n,str(vals[s]),run(s,n,vals[s]),flush=True)
            except ValueError as e:print('FAIL',e,flush=True)



