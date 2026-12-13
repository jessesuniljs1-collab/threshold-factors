"""Exact sign verifier. Integer interval estimates, assertions required."""
from pathlib import Path
import json,sys
from functools import lru_cache
from math import isqrt
assert __debug__
D=10**22
W=10**8
def check(n):
    m=3*n+5
    data=dict(json.loads(Path(__file__).with_name(f'r8c_lp{n}.json').read_text()))
    def cover(p,k):
        if p in data:return
        assert len(p)<m
        cover(p+p[-1],k)
        if k<n-1:cover(p+('+' if p[-1]=='-' else '-'),k+1)
    cover('+',0)
    R=1024
    @lru_cache(None)
    def cosines(i):
        # cos(x/(2n)) via fixed-point terms. x/(2n) <= 10.
        assert i<=20*n*R
        a=D;c=D
        for j in range(1,41):
            a=-a*i*i//((2*n*R)**2*(2*j-1)*(2*j))
            c+=a
        # each rounding error propagated by at most cosh(10)<30000.
        # remainder <=10^82/82! < 1/D. total < 2*10^6 / D
        v=[D,c]
        for j in range(2,2*m):v.append(2*c*v[-1]//D-v[-2])
        # recurrence forced error <= 10^7 / D per step, sum <= (2m)^2 times it
        return v
    best=10**20
    for p,w in data.items():
        assert len(p)==len(w)<=m and all(type(t)==int and t>=0 for t in w)
        z=[(2*j+1,t*(-1)**j*(1 if p[j]=='+' else -1)) for j,t in enumerate(w) if t]
        E=sum(w)*10**7*(2*m)**2
        fourth=sum(abs(t)*l**4 for l,t in z)
        end=(isqrt((sum(w)+10*W)//W)+1)*R
        # chord error using an upper bound for second derivative from its own chord
        def val(i):
            v=cosines(i)
            return i*i*(W*D//R**2)-sum(t*v[l] for l,t in z)-E,2*W*D+(sum(t*l*l*v[l] for l,t in z)+E*(2*m)**2)//(4*n*n)+1
        def test(i,j,a,b):
            nonlocal best
            h=(j-i)**2
            upper=max(0,a[1],b[1])+fourth*D*h//(8*R**2*(2*n)**4)+1
            low=(min(a[0],b[0])-upper*h//(8*R**2)-1)//D
            if low>=742000000 or j-i==1:
                best=min(best,low)
                return
            k=(i+j)//2
            u=val(k)
            test(i,k,a,u);test(k,j,u,b)
        test(0,end,val(0),val(end))
    return best
if __name__=='__main__':
    for n in (list(map(int,sys.argv[1:])) or range(3,51)):
        value=check(n)
        print(n,value,flush=True)
        assert value>=([0,0,0,442,529,579,624,654,682,702,722,736]+[742]*39)[n]*10**6

