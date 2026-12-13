"""Standalone exact verifier. Run with ordinary Python, no -O, from any directory.
The generator and any of its heuristics are outside the trusted calculation.
"""
import json,sys
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
HERE=Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("assertions required")

def monic(roots):
    # multiply by x-i
    v=[1]
    for i in roots:
        v=[-i*v[0]]+[v[j-1]-i*v[j] for j in range(1,len(v))]+[1]
    return v

def geom(y,n):
    # Positive geometric K = 1 + Bernoulli(q)*K', q=y/(1+y).
    # common scale b**n. Distinct from the generator's Stirling recurrence.
    a,b=y.numerator,y.denominator
    m=[b**n]
    for j in range(1,n+1):
        v=(a+b)*m[0]+a*sum(comb(j,i)*m[i] for i in range(1,j))
        assert v%b==0
        m.append(v//b)
    return m

def dot(c,v):
    return sum(x*y for x,y in zip(c,v))

def certify_lower(s,witness):
    roots,u,v=witness
    assert 0<u and 0<v
    assert len(roots)<=s-1 and sorted(set(roots))==roots
    assert all(type(i)==int and i>=1 for i in roots)
    # Direct check through the last integer root. Every later factor is positive.
    p=monic(roots)
    for k in range(1,max(roots,default=0)+1):
        z=0
        for c in reversed(p): z=z*k+c
        assert z>=0
    m=geom(F(u,v),s+1)
    Z,M,Q=[dot(p,m[j:]) for j in (0,1,2)]
    assert Z>0 and Q>M>0 and (Q-M)*Z<=M*M
    return F(Q-M,M)

def certify_upper(s,R,rows):
    assert R>=12 and s>=6
    d=s-1
    y=(R/s-1)/2
    assert y>0
    for un,ud,tn,td,roots in rows:
        z=F(un,ud)
        assert z>y and td>0
        assert len(roots)==d and len(set(roots))==d
        assert all(type(k)==int and k>=1 for k in roots)
        W=monic(roots)
        m=geom(y,d+2)
        cost=[td*td*m[j+2]-2*tn*td*m[j+1]+tn*tn*m[j] for j in range(d+1)]
        A,B=dot(W,cost),dot(W,m)
        assert B
        if B<0:A,B=-A,-B
        # L(W)=0. It suffices to test all d Lagrange basis polynomials.
        L=[B*v-A*w for v,w in zip(cost,m)]
        assert dot(W,L)==0
        for i in roots:
            # synthetic division by X-i, also evaluate quotient at i
            a=0
            value=derivative=0
            for j in range(d-1,-1,-1):
                a=W[j+1]+i*a
                value+=L[j]*a
                derivative=derivative*i+a
            assert W[0]+a*i==0 and derivative!=0
            assert value*derivative>=0
        t=F(tn,td)
        g=min(t*t,F(A,B*td*td))
        for r in [R*y/z,R]:
            assert g>r+(r-t)**2
        y=z
    assert y>=10*s

def v_interval(s):
    # Lemma 3 and the strict order reduction of round 2. Enclose every Laguerre zero.
    alpha=(s-1)%2
    n=(s-1-alpha)//2+2
    coeff=[(-1)**j*comb(n+alpha,n-j)*factorial(n)//factorial(j) for j in range(n+1)]
    def sign(x):
        a,b=x.numerator,x.denominator
        u=0
        for j,c in enumerate(reversed(coeff)): u=u*a+c*b**j
        return (u>0)-(u<0)
    roots=[]
    x=F(0)
    step=F(1,16)
    fx=sign(x)
    while len(roots)<n and x<5*n+10:
        y=x+step
        fy=sign(y)
        if not fy:roots.append((y,y))
        if fx*fy<0:
            l,h=x,y
            for _ in range(67):
                a=(l+h)/2
                if sign(a)*fx>0:l=a
                else:h=a
            roots.append((l,h))
        x,fx=y,fy
    assert len(roots)==n and roots[0][0]>0
    def gap(x,y):
        assert 0<x<y
        return (x-y)**2/(4*x*y)
    v0=min(gap(x[1],y[0]) for x,y in zip(roots,roots[1:]))
    v1=min(gap(x[0],y[1]) for x,y in zip(roots,roots[1:]))
    assert 0<=v1-v0<F(1,10**16)
    if s<=2:
        # The corresponding one-rate densities are exponentials and Erlang(2).
        assert v0<=F(1,s)<=v1
        return F(1,s),F(1,s)
    return v0,v1

def down(x,d):
    scale=10**d
    q=x*scale//1
    return f'{q//scale}.{q%scale:0{d}d}'
def up(x,d):
    scale=10**d
    return down(F(-((-x)*scale//1),scale),d)

def main():
    src={}
    for lo in [6,26,34,38]:
        for line in (HERE/f"x1bounds{lo}.jsonl").read_text('ascii').splitlines():
            s,w,a,b,rows=json.loads(line)
            assert s not in src
            src[s]=(w,F(a,b),rows)
    assert set(src)==set(range(6,41))
    count=0
    print('s,lower,upper,v_lo,v_hi,Bv_lo,Bv_hi,Bs2_lo,Bs2_hi,intervals')
    for s in range(1,41):
        if s<=5:
            # Known upper bounds (LK Thm 2.7, Ait-Haddou Thm 1.2(i)).
            # The midpoint powers have y=1 and T proportional to binom(k-1,s-1).
            w,R,rows=[list(range(1,s)),1,1],F(2*s),[]
        else:
            w,R,rows=src[s]
            certify_upper(s,R,rows)
        r=certify_lower(s,w)
        assert r<=R
        if s<=5:assert r==R
        v,V=v_interval(s)
        count+=len(rows)
        print(s,down(r,5),up(R,5),down(v,10),up(V,10),
              down(r*v,5),up(R*V,5),down(r/(s*s),6),up(R/(s*s),6),len(rows),sep=',')
    print('Verified 40 witnesses, 35 upper covers,',count,'intervals. s<=5 upper values from the cited literature.',file=sys.stderr)
if __name__=='__main__':main()
