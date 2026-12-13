"""Private exact integer verifier. Inputs k and offsets from 2k+k%2."""
from math import factorial
from pathlib import Path
import sys

out = Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('assertions required')
def translate(u):
    v=u[:]
    for i in range(len(v)-2,-1,-1):
        v[i:-1]=[a+b for a,b in zip(v[i:-1],v[i+1:])]
    return v
def positive(p,R):
    n=len(p)-1
    u=[c*R**i for i,c in enumerate(p)]
    shift=max(0,max(abs(c).bit_length() for c in u)-8*n-200)
    u=[c>>shift for c in u]
    assert min(translate(u))>0,'tail'
    v=translate(u[::-1])[::-1]
    def check(q,d):
        if min(q)>0:return
        assert d and q[0]>0 and q[-1]>0,('split',d)
        left=[];right=[]
        for i in range(n,-1,-1):
            left.append(q[0]<<i)
            right.append(q[-1]<<i)
            q=[x+y for x,y in zip(q,q[1:])]
        check(left,d-1)
        check(right[::-1],d-1)
    q=[c*factorial(i)*factorial(n-i) for i,c in enumerate(v)]
    shift=max(0,max(abs(c).bit_length() for c in q)-8*n-200)
    check([c>>shift for c in q],40)
def verify(k,o):
    a=k%2
    H=[2*k+a+i for i in o]
    r=2*k-2+a+2*len(H)
    J=[j for j in range(2-a,r+1,2) if j not in H]
    assert len(J)==k-1+a and all(sum(i>j for i in J)%2==0 for j in H)
    p=[1]
    for j in J:p=[v-j*j*u for u,v in zip(p+[0],[0]+p)]
    m=[1]
    for i in range(k):m.append(m[-1]*(2*i+1))
    g=[c*t for c,t in zip(p,m[1-a:])]
    b=5*k+120
    def val(f,x):
        v=0
        for c in reversed(f):v=((v*x)>>b)+(c<<b)
        return v
    dg=[i*c for i,c in enumerate(g) if i]
    x=((731228*k+30000+400000*a-310000)<<b)//1000000
    for _ in range(25):
        dx=(val(g,x)<<b)//val(dg,x)
        x-=dx
        if abs(dx)<4:break
    l,h=x-4,x+4
    assert 0<l<h<k<<b and val([-c for c in g],l)>0 and val(g,h)>0,'bracket'
    w=[(1<<b,1<<b)]
    for i in range(k):
        u,v=w[-1]
        w.append(((u*l*(2*i+1))>>b,-((-v*h*(2*i+1))>>b)))
    # floor to B significant bits on both sides of dot products.
    B=5*k+120
    def pack(c):
        s=max(0,abs(c).bit_length()-B)
        return c>>s,s
    T=[(pack(u),pack(v)) for u,v in w[1-a:]]
    d=k-2+a
    lower=[0]*(d+1)
    if not a:
        u=sum(c*(s if c>0 else t) for c,(s,t) in zip(p,w))
        v=sum(c*(t if c>0 else s) for c,(s,t) in zip(p,w))
        lower=[c*(u if c>0 else v) for c in p[:d+1]]
    for count,j in enumerate(reversed(J)):
        q=[1]
        for c in p[-2:0:-1]:q.append(c+j*j*q[-1])
        q.reverse()
        assert -j*j*q[0]==p[0]
        A=[pack(abs(c)) for c in q]
        u=v=0
        for c,(f,s),((g,t),(h0,t0)) in zip(q,A,T):
            lo=f*g<<(s+t)
            hi=(f+(s>0))*(h0+(t0>0))<<(s+t0)
            if c>0:u+=lo;v+=hi
            else:u-=hi;v-=lo
        assert (u>0 if count%2==0 else v<0),('weight',j)
        scale=2*j**(2*a)
        left,sl=pack(u*scale)
        right,sr=pack(-v*scale)
        for i,((f,s),c) in enumerate(zip(A,q[:d+a])):
            z,t=(left,sl) if c>0 else (right,sr)
            lower[i+1-a]+=(f+(z<0 and s>0))*z<<(s+t)
    positive(lower,4*r*r)
    assert (l*10**24>>b)==(h*10**24>>b)
    return l*10**24>>b
if __name__ == '__main__':
    from r11a_check import read_integer_rows

    rows = read_integer_rows()
    for k in map(int, sys.argv[1:]):
        offsets, expected = rows[k]
        actual = verify(k, offsets)
        assert actual == expected
        print(k, actual, 'PASS', flush=True)
