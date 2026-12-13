import sympy as S,json,sys
from pathlib import Path
# Exterior-cover generator (untrusted) and exact row checks (trusted): ../common
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'common'))
from math import prod
Y,R=S.symbols("y r")
P=lambda a:S.Poly(a,Y,domain=S.ZZ)
# The saved active sets and pole enclosures are seeds only.
sys.set_int_max_str_digits(100000)
saved = {
    s: json.loads(Path(__file__).with_name(f'r11d_{s}.json').read_text(encoding='ascii'))
    for s in range(41, 71)
}
data = {s: (row[1], 1, 1) for s, row in saved.items()}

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
    assert 0 <= L <= U
    # Cheap sufficient test by interval Horner on positive endpoints.
    c=list(map(int,p.all_coeffs()))
    a,b=int(L.p),int(U.p)
    e,f=int(L.q),int(U.q)
    low=c[0]
    den=1
    for k in c[1:]:
        if low>=0: low*=a;den*=e
        else: low*=b;den*=f
        low+=k*den
    if low>0:return True

    den=int(S.ilcm(L.q,U.q))
    a,b=int(L*den),int(U*den)
    # translate to P(L+(U-L)x), reverse, then shift x by 1
    n=len(c)-1
    v=fmpz_poly([k*den**(n-i) for i,k in enumerate(c[::-1])])
    w=v(fmpz_poly([a,b-a]))
    if w.degree()!=n or w[0]<=0:return False
    return min(fmpz_poly(list(reversed(w.coeffs())))(fmpz_poly([1,1])).coeffs())>0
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


from flint import fmpz_poly
def fp(p):return fmpz_poly(list(map(int,reversed(p.all_coeffs()))))
def factors(p,x):
    return [S.Poly.from_list(list(map(int,reversed(v.coeffs()))),x,domain=S.ZZ) for v,e in p.factor()[1]]
def elim(g,eq):
    # resultant evaluated with constant degree, Newton interpolation
    v=[fp(P(x)) for x in S.Poly(eq,R).all_coeffs()]
    from functools import reduce
    common=reduce(lambda a,b:a.gcd(b),v)
    G=fp(g)
    assert G.gcd(common).degree()==0
    v=[a//common for a in v]
    n=(len(v)-1)*G.degree()
    from math import factorial
    vals=[]
    for i in range(n+1):
        p=v[0]
        for a in v[1:]:p=p*i+a
        assert p.degree()==max(a.degree() for a in v)
        vals.append(int(G.resultant(p)))
    basis=fmpz_poly([1]); ans=fmpz_poly()
    for i in range(n+1):
        c,r=divmod(vals[0],factorial(i));assert not r
        ans+=basis*c
        basis*=fmpz_poly([-i,1])
        vals=[b-a for a,b in zip(vals,vals[1:])]
    return ans
def fast_factors(res):
    from flint import nmod_poly
    res=res//res.content()
    if res.leading_coefficient()<0:res=-res
    c=list(map(int,res.coeffs()))
    possible=set(range(1,res.degree()//2+1))
    for prime in S.primerange(1009,1600):
        if c[-1]%prime==0:continue
        degs={0}
        for v,e in nmod_poly(c,int(prime)).factor()[1]:
            for _ in range(e):degs|={a+v.degree() for a in degs}
        possible &= degs
        if not possible:
            return [S.Poly.from_list(c[::-1],R,domain=S.ZZ)]
    return factors(res,R)
def cross(p,l,b):
    return p.eval(l)*p.eval(b)<0
candidates = {}
for s, row in saved.items():
    nodes, moved, q_text = row[1], row[2], row[4]
    q = Q(q_text)
    other = tuple(sorted(set(nodes) - {moved} | {moved + 2})) if moved is not None else tuple(nodes)
    candidates[s] = q / (1 - q), tuple(nodes), other

def solve(s, *, exterior=False):
    I,u,v=data[s]
    mid,I,K0=candidates.get(s,(Q(u,v),tuple(I),tuple(I)))
    mix=next(iter(set(I)-set(K0)),None)
    print('start',s,mix,flush=True)
    assert tuple(sorted(set(I)))==I and len(I)==s-1 and min(I)>0 and all(type(i)==int for i in I)
    def valid(J):return all(prod(k-i for i in J)>=0 for k in range(1,max(J)+1))
    assert valid(I)
    z,m,a=moments(I)
    h=a.diff()*z-a*z.diff()
    d=m.diff()*z-m*z.diff()

    J=I
    if mix:
        J=tuple(i for i in I if i!=mix)
        Z,M,A=moments(J)
        h,d=A*z-a*Z,M*z-m*Z
        c=h.gcd(d)
        h,d=h.exquo(c),d.exquo(c)
        f=h.diff()*d-d.diff()*h

    else:
        f=a*z-m*z-m*m

    L0,U0=mid-Q(1,10**5),mid+Q(1,10**5)
    g,=[p for p in factors(fp(f),Y) if cross(p,L0,U0)]
    assert pos(g.diff(),L0,U0) or pos(-g.diff(),L0,U0)
    ((l,b),e),=g.intervals(inf=L0,sup=U0,eps=Q(1,10**70))
    y=(l+b)/2
    if d.eval(y)<0:h,d=-h,-d
    H=h.eval(y)/d.eval(y)
    if mix:
        # smaller root of target equation
        B=(a.eval(y)-H*m.eval(y))/z.eval(y)
        from math import isqrt
        delta=(H-1)**2+4*B
        r=(H-1-Q(isqrt(int(delta*10**110)),10**55))/2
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
            # Extra root (A-rM)/(M-rZ) is strictly between mix and mix+2.
            for t in (lo,hi):
                D=M*t.q-Z*t.p
                N=A*t.q-M*t.p
                assert pos((N-D*mix)*D,l,b) and pos((D*(mix+2)-N)*D,l,b)
            zk,mk,_=moments(K)
            assert pos(z*lo.p-m*lo.q,l,b) and pos(mk*hi.q-zk*hi.p,l,b)
    else:
        assert pos(m*lo.q-z*lo.p,l,b) and pos(z*hi.p-m*hi.q,l,b)
    print("elim",s,flush=True)
    res=elim(g,eq)
    assert res
    print("factor",s,flush=True)
    fac=fast_factors(res)
    poly,=[p for p in fac if cross(p,lo,hi)]
    for p in fac:
        if p!=poly:assert pos(p,lo,hi) or pos(-p,lo,hi)
    print('degree',s,g.degree(),poly.degree(),flush=True)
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
        assert cross(p,left,right) and (pos(p.diff(),left,right) or pos(-p.diff(),left,right))
    return [s,I,mix,digits(lo),digits(l/(1+l)),str(g.as_expr()),str(poly.as_expr()),str(L),str(U),count]


if __name__ == '__main__':
    args = sys.argv[1:]
    exterior = '--exterior' in args
    for degree in (int(a) for a in args if a != '--exterior'):
        answer = solve(degree, exterior=exterior)
        assert json.loads(json.dumps(answer[:-3])) == saved[degree][:-3]
        if exterior:
            # Every generated exterior row is re-checked in exact arithmetic inside outer().
            print(degree, answer[3], 'PASS local proof and exterior cover,',
                  answer[-1], 'rows; archived run', saved[degree][-1], 'rows', flush=True)
        else:
            print(degree, answer[3], 'PASS local proof', flush=True)
