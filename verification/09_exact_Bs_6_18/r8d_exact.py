import sympy as S,json,sys
from pathlib import Path
# Exterior-cover generator (untrusted) and exact row checks (trusted): ../common
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'common'))
from math import prod
Y,R=S.symbols("y r")
P=lambda a:S.Poly(a,Y,domain=S.ZZ)
# Active sets from the manuscript appendix. Use the saved decimal
# enclosures only as seeds for recomputation.
nodes = [
    (1,2,3,5,6), (1,2,3,4,7,8), (1,2,3,5,6,8,9),
    (1,2,3,4,6,7,10,11), (1,2,3,4,5,8,9,12,13),
    (1,2,3,4,6,7,9,10,15,16), (1,2,3,4,5,7,8,11,12,17,18),
    (1,2,3,4,5,6,9,10,13,14,19,20),
    (1,2,3,4,5,7,8,11,12,16,17,22,23),
    (1,2,3,4,5,6,8,9,12,13,18,19,25,26),
    (1,2,3,4,5,7,8,10,11,15,16,20,21,28,29),
    (1,2,3,4,6,7,10,11,15,16,22,23,31,32,75,76),
    (1,2,3,4,5,8,9,12,13,18,19,25,26,34,35,81,82),
]
raw = Path(__file__).with_name('r8d_run.txt').read_bytes()
lines = raw.decode('utf-16' if raw.startswith(b'\xff\xfe') else 'utf-8-sig').splitlines()
saved = {row[0]: row for row in (json.loads(line) for line in lines if line.startswith('['))}
data = {}
for degree, active in enumerate(nodes, 6):
    q = S.Rational(saved[degree][2])
    y = q / (1 - q)
    data[degree] = active, y.p, y.q

def moments(I,n=2):
    v=[prod(k-i for i in I) for k in range(1,len(I)+2)]
    c=[]
    while v:
        c.append(v[0])
        v=[b-a for a,b in zip(v,v[1:])]
    z=P(sum(a*Y**j for j,a in enumerate(c)))
    out=[z]
    for _ in range(n):
        z=P(1+Y)*(z+P(Y)*z.diff())
        out.append(z)
    return out
from math import comb
from functools import lru_cache
assert __debug__
Q=S.Rational
moments=lru_cache(None)(moments)
def pos(p,L,U):
    # coefficients after y=(L+Ut)/(1+t), scaled to integers
    den=S.ilcm(L.q,U.q)
    a,b=int(L*den),int(U*den)
    c=list(map(int,p.all_coeffs()))
    w=c[:1]
    power=1
    for j,x in enumerate(c[1:],1):
        power*=den
        w=[a*v+b*u+x*power*comb(j,i) for i,(v,u) in enumerate(zip(w+[0],[0]+w))]
    return min(w)>0

def outer(s,lo,hi,L,U):
    from fractions import Fraction as F
    from x1upper import tryone
    from x1verify import geom, monic, dot

    count=0
    D=10**14
    lo,hi,L,U=map(lambda x:F(int(x.p),int(x.q)),(lo,hi,L,U))
    assert lo>=12
    for y,end in [((lo/s-1)/2,L),(U,10*s)]:
        p=None
        while y<end:
            u,p,t,*_=tryone(s,lo,y,p)
            assert u and u<lo,(s,'gap',float(y),p)
            v=F((D*y*lo)//u-1,D)
            assert v>y,(s,'step',float(y))
            # Independently verify each generated row
            assert len(set(p))==len(p)==s-1 and all(type(i)==int and i>0 for i in p)
            w=monic(p)
            m=geom(y,s+1)
            cost=[m[j+2]*t.denominator**2-2*t.numerator*t.denominator*m[j+1]+t.numerator**2*m[j] for j in range(s)]
            a,b=dot(w,cost),dot(w,m)
            g=min(t*t,F(a,b*t.denominator**2))
            for r in (lo*y/v,hi):assert g>r+(r-t)**2
            lam=[(x*b-a*z)*(1 if b>0 else -1) for x,z in zip(cost,m)]
            assert dot(w,lam)==0
            for i in p:
                assert dot(monic([k for k in p if k!=i]),lam)*prod(i-k for k in p if i!=k)>=0
            y=v
            count+=1
    return count

def solve(s, *, exterior=False):
    I,u,v=data[s]
    I=tuple(I)
    assert len(set(I))==len(I)==s-1 and min(I)>0
    def valid(J):return all(prod(k-i for i in J)>=0 for k in range(1,max(J)+1))
    assert valid(I)
    z,m,a=moments(I)
    h=a.diff()*z-a*z.diff()
    d=m.diff()*z-m*z.diff()
    mix={7:8,9:10,13:19}.get(s)
    J=I
    if mix:
        J=tuple(i for i in I if i!=mix)
        Z,M,A=moments(J)
        h,d=A*z-a*Z,M*z-m*Z
        c=h.gcd(d)
        h,d=h.exquo(c),d.exquo(c)
        f=h.diff()*d-d.diff()*h
        mid={7:1,9:Q(1101267,10**6),13:Q(1198924,10**6)}[s]
    else:
        f=a*z-m*z-m*m
        mid=Q(u,v)
    L0,U0=mid-Q(1,10**5),mid+Q(1,10**5)
    g,=[p for p,e in f.factor_list()[1] if p.count_roots(L0,U0)]
    assert g.is_irreducible
    ((l,b),e),=g.intervals(inf=L0,sup=U0,eps=Q(1,10**70))
    y=(l+b)/2
    if d.eval(y)<0:h,d=-h,-d
    H=h.eval(y)/d.eval(y)
    if mix:
        # smaller root of target equation
        B=(a.eval(y)-H*m.eval(y))/z.eval(y)
        r=(H-1-S.sqrt((H-1)**2+4*B))/2
        eq=(a*d-h*m).as_expr()+R*(h*z).as_expr()-(R**2+R)*(d*z).as_expr()
    else:
        r=m.eval(y)/z.eval(y)
        eq=m.as_expr()-R*z.as_expr()
    def bracket(x):
        k=int(S.floor(x*10**38))
        return Q(k-1,10**38),Q(k+2,10**38)
    lo,hi=bracket(r)
    assert pos(d,l,b) and pos(z,l,b) and pos(h*hi.q-d*(2*hi.p+hi.q),l,b)
    if mix:
        for t,sign in [(lo,-1),(hi,1)]:
            assert pos(((a*d-h*m)*t.q**2+h*z*t.p*t.q-d*z*(t.p**2+t.p*t.q))*sign,l,b)
        assert (A*d-h*M)*z==(a*d-h*m)*Z
        K=tuple(sorted(J+(mix+(-2 if mix==8 else 2),)))
        assert valid(K)
        if s==7:
            assert l==b==1 and r==15 and m.eval(1)==15*z.eval(1)
        else:
            # Extra root (A-rM)/(M-rZ) is strictly between mix and mix+1.
            for t in (lo,hi):
                D=M*t.q-Z*t.p
                N=A*t.q-M*t.p
                assert pos((N-D*mix)*D,l,b) and pos((D*(mix+1)-N)*D,l,b)
            zk,mk,_=moments(K)
            assert pos(z*lo.p-m*lo.q,l,b) and pos(mk*hi.q-zk*hi.p,l,b)
    else:
        assert pos(m*lo.q-z*lo.p,l,b) and pos(z*hi.p-m*hi.q,l,b)
    res=S.Poly(S.resultant(g.as_expr(),eq,Y),R,domain=S.ZZ)
    assert res
    poly,=[p for p,e in res.factor_list()[1] if p.count_roots(lo,hi)]
    assert poly.is_irreducible and poly.count_roots(lo,hi)==1
    if not mix:
        h0,h1=bracket(H)
        assert pos(h*h0.q-d*h0.p,l,b) and pos(d*h1.p-h*h1.q,l,b)
    tests=[z,d]
    if mix:
        tests.extend([h*m-a*d,Z*(1 if Z.eval(y)>0 else -1)])
        # derivative of gap is H' (r-M/Z)
        for t in (lo,hi):
            tests.append(f.exquo(g)*(Z*t.p-M*t.q)*Z*(1 if g.diff().eval(y)>0 else -1))
        tests.append(g.diff()*(1 if g.diff().eval(y)>0 else -1))
        slopes=[(h,d)]
    else:
        tests.append(h.diff()*d-d.diff()*h)
        slopes=[(P(t.p),P(t.q)) for t in (h0,h1)]
    for n,w in slopes:
        tests.append(n*m-a*w)
        for j,i in enumerate(I):
            if i==mix:continue
            Zj,Mj,Aj=moments(tuple(k for k in I if k!=i))
            tests.append(((Aj*z-a*Zj)*w-(Mj*z-m*Zj)*n)*(-1)**(s-2-j))
    for width in [100,50,25,10,5,2,1]:
        L=Q(int(1000*y)-width,1000)
        U=Q(int(1000*y)+width+1,1000)
        assert L<l<=b<U
        if all(pos(p,L,U) for p in tests):break
    else:raise ValueError(('local',s,[j for j,p in enumerate(tests) if not pos(p,L,U)]))
    print('local',s,L,U,flush=True)
    count=outer(s,lo,hi,L,U) if exterior else None
    def digits(x):
        k=int(S.floor(x*10**30+Q(1,2)))
        return f'{k//10**30}.{k%10**30:030d}'
    assert digits(lo)==digits(hi) and digits(l/(1+l))==digits(b/(1+b))
    for p,t in [(poly,lo),(g,l/(1+l))]:
        k=int(S.floor(t*10**30+Q(1,2)))
        left,right=Q(2*k-1,2*10**30),Q(2*k+1,2*10**30)
        if p==g:left,right=left/(1-left),right/(1-right)
        assert p.count_roots(left,right)==1
    return [s,digits(lo),digits(l/(1+l)),str(g.as_expr()),str(poly.as_expr()),str(L),str(U),count]


if __name__ == '__main__':
    args = sys.argv[1:]
    exterior = '--exterior' in args
    for degree in (int(a) for a in args if a != '--exterior'):
        answer = solve(degree, exterior=exterior)
        assert json.loads(json.dumps(answer[:-3])) == saved[degree][:-3]
        if exterior:
            # Every generated exterior row is re-checked in exact arithmetic inside outer().
            print(degree, answer[1], 'PASS local proof and exterior cover,',
                  answer[-1], 'rows; archived run', saved[degree][-1], 'rows', flush=True)
        else:
            print(degree, answer[1], 'PASS local proof', flush=True)
