"""Exact signs at the outermost two sites. Run with python -B."""
from math import prod
import sys
def poly(k):
    p=[1]
    for j in range(2-k%2,2*k,2):
        p=[b-j*j*a for a,b in zip(p+[0],[0]+p)]
    return p
def evaluate(p,x,b):
    v=p[-1]
    for i,a in enumerate(reversed(p[:-1]),1):
        v=v*x+(a<<(i*b))
    return v
def test(k,b):
    p=poly(k)
    m=[1]
    for i in range(k):m.append(m[-1]*(2*i+1))
    g=[a*c for a,c in zip(p,m[1-k%2:])]
    l,h=0,k<<b
    def approx(t):
        v=g[-1]<<b
        for a in g[-2::-1]:v=((v*t)>>b)+(a<<b)
        return v
    while h-l>1:
        t=(l+h)//2
        if approx(t)<0:l=t
        else:h=t
    assert evaluate(g,l,b)<0<evaluate(g,h,b)
    out=[]
    for j in (2*k-2+k%2,2*k-4+k%2):
        q=[1]
        for a in p[-2:0:-1]:q.append(a+j*j*q[-1])
        assert p[0]==-j*j*q[-1]
        f=[a*c for a,c in zip(q[::-1],m[1-k%2:])]
        def bound(t,u):
            return evaluate([max(0,a) for a in f],t,b)+evaluate([min(0,a) for a in f],u,b)
        out.append('+' if bound(l,h)>0 else '-' if bound(h,l)<0 else '?')
    print(k,b,(l*10**10)>>b,*out,flush=True)
if __name__=='__main__':
    for x in sys.argv[1:]:
        k=int(x)
        test(k,4*k+60)

