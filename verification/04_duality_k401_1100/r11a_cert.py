"""Private 11A. Ball certificates. Run with assertions enabled."""
from flint import arb,arb_poly as Poly,ctx
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import time,sys,traceback
if not __debug__:raise RuntimeError("assertions required")
out=Path(__file__).resolve().parent
def cert(k,o,debug=False):
    start=time.perf_counter()
    def tick(name):
        if debug:print(name,time.perf_counter()-start,flush=True)
    a=k%2
    base=2*k+a
    H=[base+i for i in o]
    r=base-2+2*len(H)
    J=[j for j in range(2-a,r+1,2) if j not in H]
    n=len(J)
    assert n==k-1+a and all(sum(i>j for i in J)%2==0 for j in H)
    ctx.prec=10*k+256
    nodes=[j*j for j in J]
    p=Poly.from_roots(nodes)
    m=[arb(1)]
    for i in range(k):m.append(m[-1]*(2*i+1))
    g=Poly([u*v for u,v in zip(p.coeffs(),m[1-a:])])
    dg=g.derivative()
    x=arb(731228*k-420000+400000*a)/1000000
    eps=arb(2)**(-7*k-120)
    for it in range(25):
        dx=(g(x)/dg(x)).mid()
        x=(x-dx).mid()
        if abs(dx)<eps:break
    l,h=x-eps,x+eps
    if debug:print(it,float(x),float(dx),g(l).rel_accuracy_bits())
    assert 0<l<h<k and g(l)<0<g(h),'bracket'
    V=l.union(h)
    X=(V*10**24).floor().unique_fmpz()
    assert X is not None and X<V*10**24<X+1
    tick('root')
    w=[arb(1)]
    for i in range(k):w.append(w[-1]*V*(2*i+1))
    B=(p*Poly(w[1-a:k][::-1])).right_shift(n)
    A=B.evaluate(nodes,algorithm='iter')
    tick('weights')
    bad=[]
    for i,t in enumerate(reversed(A)):
        z=-t if i%2 else t
        if z<0:bad.append(J[-1-i]-base)
        else:assert z>0,('uncertain',i)
    if bad:return None,bad
    def tree(i,j):
        if j-i==1:return Poly([-nodes[i],1]),Poly([A[i]*(2*nodes[i] if a else 2)])
        h=(i+j)//2
        f,u=tree(i,h)
        g,v=tree(h,j)
        return f*g,u*g+v*f
    Q=tree(0,n)[1]
    if not a:
        Q=Q.left_shift(1)+p*sum(u*v for u,v in zip(p.coeffs(),w))
        assert Q[n].contains(0)
        Q=Q.truncate(n)
    assert Q.degree()==n-1
    tick('Q')
    ctx.prec=3*k+200
    u=[c*(r*r)**i for i,c in enumerate(Q.coeffs())]
    def check(u,d):
        if all(c>0 for c in u):return
        assert d and u[0]>0 and u[-1]>0,('split',d)
        for v in (u,u[::-1]):
            ctx.prec=3*k+200
            t=Poly(v)(Poly([1,1])).coeffs()
            assert len(t)==n
            check(t,d-1)
    try:
        check(u,8)
    except AssertionError:
        # Pass a common fixed-point lower polynomial to the round 10 verifier.
        from r10a_cert import positive
        endpoints=[tuple(map(int,c.lower().man_exp())) for c in u]
        shift=max(m.bit_length()+e if m>0 else abs(m).bit_length()+e
                  for m,e in endpoints if m) - 8*n-256
        lower=[(m << (e-shift) if e>=shift else m >> (shift-e))
               if m else 0 for m,e in endpoints]
        positive(lower,1)
    tick('positive')
    return int(X),[]
def run(k,o,debug=False):
    history=[]
    try:
        for _ in range(60):
            x,bad=cert(k,o,debug)
            if not bad:return o,x,'PASS',history
            history.append((o,bad))
            j=bad[0]
            count=len(o)-1-j//2-sum(i>j for i in o)
            step=2 if count%2 else -2
            m=j+step
            while m not in o and m<2*len(o) and m>-2*k:m+=step
            assert m>-2*k
            o=sorted((set(o)|{j})-{m})
            while 2*len(o)-2 in o:o.pop()
        raise ValueError("pivot limit")
    except Exception:return o,0,'FAIL',history+[traceback.format_exception_only(type(sys.exc_info()[1]), sys.exc_info()[1])[0].strip()]
seed=[-20,-10,-4,-2,4,6]
def block(t):
    start,end,o=t
    with (out/f'r11a_cert_{start}_{end}.txt').open('w') as f:
        for k in range(start,end+1):
            new,x,status,hist=run(k,o)
            print(k,','.join(map(str,new)),x,status,repr(hist),file=f,flush=True)
            if status=='PASS':o=new
if __name__=='__main__':
    if len(sys.argv)==2:print(run(int(sys.argv[1]),seed,True))
    else:
        lo,hi,size,workers=map(int,sys.argv[1:5])
        o=list(map(int,sys.argv[5].split(','))) if len(sys.argv)>5 else seed
        with ProcessPoolExecutor(workers) as pool:
            list(pool.map(block,[(i,min(i+size-1,hi),o) for i in range(lo,hi+1,size)]))

