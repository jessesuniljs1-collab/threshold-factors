"""Exact finite-grid simplex for a quadratic tilt of polynomial-geometric tails.
The upper test is a relaxation. Track real denominators via integer moments.
No solver, no floating-point feasibility decisions.
"""
from fractions import Fraction as F
from functools import lru_cache

@lru_cache(maxsize=1024)
def moments(d,y):
    # k=1+Geom, y=q/(1-q), common factor denominator(y) ** d.
    # E k^j = sum_i S(j+1,i+1) i! y^i
    a,b=y.numerator,y.denominator
    out=[]
    row=[b**d]
    for j in range(d+1):
        out.append(sum(row))
        if j<d:
            row=[row[0]]+[(i+1)*x + i*(row[i-1]//b)*a
                           for i,x in enumerate(row[1:]+[0],1)]
    return out

def polyr(roots):
    p=[1]
    for x in roots:
        p=[b-x*a for a,b in zip(p+[0],[0]+p)]
    return p

def sums(y,roots):
    p=polyr(roots)
    v=moments(len(roots)+2,y)
    return [sum(a*b for a,b in zip(p,v[i:])) for i in range(3)]

BIG=10**5
def optimize(d,y,t,roots=None,limit=4000):
    # minimize E[(K-t)^2] conditional on positive integers,
    # constrained T(k)>=0 at k=1,...,BIG. enumerate improving pivots.
    if roots is None: roots=range(1,d+1)
    p=polyr(roots)
    v=moments(d+2,y)
    Z,M,Q=[sum(a*b for a,b in zip(p,v[i:])) for i in range(3)]
    assert Z!=0
    a,b=t.numerator,t.denominator
    D={}
    for i in roots:
        u,res=0,0
        for j in range(d-1,-1,-1):
            u=p[j+1]+i*u
            res+=u*v[j]
        D[i]=res
    assert len(D)==d
    for it in range(limit):
        best=None
        A=b*Q-2*a*M
        for j,i in enumerate(sorted(D)):
            # sign of P' at i divided by Z
            sign=(1 if Z>0 else -1)*(-1 if (d-1-j)%2 else 1)
            # reduced cost sign relative to oriented derivative
            e=(b*(M+i*Z)-2*a*Z)*Z+(b*i*i-2*a*i)*D[i]*Z-A*D[i]
            if e*sign>=0: continue
            z=i-sign
            while z in D: z-=sign
            if z<1 or z>BIG:
                z=BIG if z<1 else 1
                while z in D:z-=sign
            delta=i-z
            zz=Z+delta*D[i]
            assert zz and ((zz>0)==(Z>0))==(delta*sign>0)
            # maximize decrease: -delta*e/(Z*zz)
            num=abs(delta*e)
            den=abs(zz)
            if best is None or num*best[1]>best[0]*den:
                best=num,den,i,z
        if best is None:
            assert Z!=0
            return F(b*A+a*a*Z,b*b*Z),tuple(sorted(D)),it,(Z,M,Q)
        _,_,i,z=best
        moves=[(i,z)]
        if abs(i-z)>=2 and (i-z)*(-1 if (d-1-sorted(D).index(i))%2 else 1)*Z>0:
            # Move the whole adjacent pair to its discrete line minimum.
            step=1 if z>i else -1
            i,j=z-2*step,z-step
            lo,hi=sorted((i,j))
            exp=[(D[i]-D[j])//(i-j)]
            exp.append(D[i]+j*exp[0])
            for v0 in (Z,M,Q):
                exp.append(v0+(i+j)*exp[-1]-i*j*exp[-2])
            def line(k):
                u,r,w=[exp[h+2]-(2*k+1)*exp[h+1]+k*(k+1)*exp[h] for h in range(3)]
                return (b*w-2*a*r,u)
            def less(l,r):
                v1,u1=line(l)
                v2,u2=line(r)
                return v1*u2<v2*u1
            mn=max([0]+[k for k in D if k<lo])+1
            mx=min([BIG+1]+[k for k in D if k>hi])-2
            if step>0: mn=lo+1
            else: mx=lo-1
            # The sampled ratio can turn twice. Bracket the first local minimum.
            leap=1
            while mn<=lo+step*leap*2<=mx and less(lo+step*leap*2,lo+step*leap):
                leap*=2
            if step>0: mx=min(mx,lo+step*leap*2)
            else: mn=max(mn,lo+step*leap*2)
            while mn<mx:
                mid=(mn+mx)//2
                if less(mid,mid+1): mx=mid
                else: mn=mid+1
            if mn not in [lo-1,lo,lo+1] and less(mn,lo+step) and less(mn,lo):
                moves=[(lo,mn),(hi,mn+1)]
        for i,z in moves:
            delta=i-z
            di=D.pop(i)
            Z,M,Q=(Z+delta*di,M+delta*(Z+i*di),Q+delta*(M+i*Z+i*i*di))
            D={j:d+delta*((di-d)//(i-j)) for j,d in D.items()}
            D[z]=di
    raise ValueError(('limit',d,y,t,roots))
