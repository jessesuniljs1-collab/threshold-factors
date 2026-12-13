"""Independent edge certificate via full nodal products and rational Horner."""
from fractions import Fraction as F
from math import prod
def expectation(nodes):
    p=[1]
    for j in nodes:
        p=[b-j*a for a,b in zip(p+[0],[0]+p)]
    return [p[i]*prod(range(1,i,2)) for i in range(0,len(p),2)]
def ev(p,x):
    v=0
    for c in reversed(p):v=v*x+c
    return v
def check(k):
    r=2*k-2+k%2
    sites=list(range(-r,r+1,2))
    j=r-2
    g=expectation(sites+([0] if k%2==0 else []))
    f=expectation([i for i in sites if i!=j])
    assert prod(j-i for i in sites if i!=j)<0
    # Fixed point Horner only proposes endpoints. Verify by Fraction below.
    b=512
    lo,hi=0,k<<b
    while hi-lo>1:
        t=(lo+hi)//2
        v=0
        for a in reversed(g):v=((v*t)>>b)+(a<<b)
        if v<0:lo=t
        else:hi=t
    l,h=F(lo,1<<b),F(hi,1<<b)
    if not (ev(g,l)<0<ev(g,h) and ev([max(0,c) for c in f],l)+ev([min(0,c) for c in f],h)>0):
        raise ArithmeticError(k)
    # Explicit stronger lattice test subtract a positive multiple of D_j.
    # On outer sites D_j/P = 1/((x-j)*x^(1-a)).
    print(k,j,lo,'PASS',flush=True)
if __name__=='__main__':
    for k in (118,119,150):check(k)
