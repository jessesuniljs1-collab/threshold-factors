"""Exact arithmetic from local witnesses. Run from workspace root without -O."""
from fractions import Fraction as Q
from pathlib import Path
from math import factorial,comb
import json
assert __debug__
def mul(x,y):
    a,b=x;c,d=y
    return a*c-b*d,a*d+b*c
def upper4():
    B,C,D,w,l=map(Q,['-0.18630544719396','-0.66440365981425','-0.81369455280603','1.039530769704','0.91297787946'])
    A=1+Q(1,10**11)
    assert 0<l<1 and B*B+C*C<Q(7,10)**2 and A-Q(7,10)+D/(1+2*l)>0
    n=24
    poly=[(B*[1,0,-1,0][j%4]+C*[0,1,0,-1][j%4]+D*(-l)**j)*2**j/factorial(j) for j in range(n+1)]
    poly[0]+=A-3*Q(2**(n+1),factorial(n+1))
    def positive(p,k):
        if min(p)>0:return
        assert k and min(p[0],p[-1])>0
        a=[];b=[]
        while p:
            a.append(p[0]);b.append(p[-1])
            p=[(x+y)/2 for x,y in zip(p,p[1:])]
        positive(a,k-1);positive(b[::-1],k-1)
    positive([sum(poly[j]*Q(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)],32)
    z=(1/(1+w*w),w/(1+w*w))
    c=(B,-C)
    M=[]
    for j in (1,2,3):
        c=mul(c,z)
        M.append(A+c[0]+D/(1+l*w)**j)
    v=2*M[2]*M[0]/M[1]**2-1
    assert 0<v<Q('0.14980826')
    return v
def harmonic(n,data):
    b,w,c=data
    assert len(c)==(n+1)//2 and b>0 and w>0 and all(type(i)==int for pair in c for i in pair)
    M=[Q(0)]*3
    for h in range(1-len(c),len(c)):
        a=sum((c[j][0]*c[j-h][0]+c[j][1]*c[j-h][1]) for j in range(len(c)) if 0<=j-h<len(c))
        t=sum((c[j][0]*c[j-h][1]-c[j][1]*c[j-h][0]) for j in range(len(c)) if 0<=j-h<len(c))
        p=a,t
        z=Q(b,b*b+(h*w)**2),Q(-h*w,b*b+(h*w)**2)
        for j in range(3):
            p=mul(p,z)
            M[j]+=p[0]
    assert min(M)>0
    return 2*M[0]*M[2]/M[1]**2-1
def fmt(y):
    return f'{y//10**10}.{y%10**10:010d}'
def table():
    data=json.loads(Path(__file__).with_name('r8c_harmonic.json').read_text())
    U={1:Q(1),2:Q(1,2),4:upper4()}
    for n in range(3,51,2):
        v=harmonic(n,data[str(n)])
        assert 0<v<1
        U[n]=v
        if n>3:U[n+1]=v/(1+v)
    ref='0.20090 0.081264 0.042880 0.026157 0.017494 0.012470 0.0093128 0.0072074 0.0057368 0.0046708 0.0038745 0.0032646 0.0027874 0.0024053 0.0020760 0.0018094 0.0015907 0.0014092 0.0012568 0.0011278 0.0010051 0.00088322 0.00078490'.split()
    tab=dict(zip(range(3,48,2),ref))
    tab.update(zip(range(4,15,2),'0.14981 0.075532 0.041349 0.025589 0.017237 0.012337'.split()))
    for n in range(1,51):
        B=([0,0,0,442,529,579,624,654,682,702,722,736]+[742]*39)[n]
        L=Q(B*10000,9869605*n*n) if n>=3 else U[n]
        assert L<=U[n]
        print(f'| {n} | {fmt(L*10**10//1)} | {fmt(-(-U[n]*10**10//1))} | {tab.get(n,"")} |')
if __name__=='__main__':table()

