"""Numerical Jacobi increment probes on small consecutive stencils."""
import mpmath as mp

def probe(k):
    mp.mp.dps=100
    a=k%2
    positive=list(range(2-a, 2*k-1+a, 2))
    sites=[-j for j in positive[::-1]]+([] if a else [0])+positive
    def product(excluded=None):
        coefficients=[1]
        for j in sites:
            if j != excluded:
                coefficients=[v-j*u for u,v in zip(coefficients+[0],[0]+coefficients)]
        return coefficients
    def expectation(coefficients, variance):
        moment=mp.mpf(1)
        out=mp.mpf(0)
        for i in range(0,len(coefficients),2):
            out+=coefficients[i]*moment
            moment*=variance*(i+1)
        return out
    p=[0]*(1-a)+product()
    V=mp.findroot(lambda x: expectation(p,x)/max(map(abs,p)),.73*k)
    weights=[expectation(product(b),V)/mp.fprod(b-j for j in sites if j!=b)
             for b in sites]
    assert min(weights)>0
    current=[mp.sqrt(w) for w in weights]
    previous=[mp.mpf(0)]*len(sites)
    prev_off=mp.mpf(0)
    beta=[mp.mpf(0)]
    for _ in range(len(sites)-1):
        residual=[j*c-prev_off*p for j,c,p in zip(sites,current,previous)]
        off=mp.sqrt(mp.fsum(x*x for x in residual))
        beta.append(off**2)
        previous,current=current,[x/off for x in residual]
        prev_off=off
    assert max(abs(beta[i]-i*V) for i in range(k+1))<mp.mpf('1e-55')
    value,index=max(((beta[i+1]-beta[i])/V,i) for i in range(k,len(beta)-1))
    print(k,index,mp.nstr(value,14))

def certify_k5():
    from flint import arb, arb_poly, ctx
    ctx.prec=1024
    sites=list(range(-9,10,2))
    p=arb_poly.from_roots(sites)
    moments=[1,1,3,15,105,945]
    g=arb_poly([p[2*i]*moments[i] for i in range(6)])
    dg=g.derivative()
    x=arb(4)
    for _ in range(20):
        x=(x-g(x)/dg(x)).mid()
    eps=arb(2)**-220
    l,h=x-eps,x+eps
    assert 0<l<h<5 and g(l)<0<g(h)
    V=l.union(h)
    weights=[]
    for b in sites:
        others=[j for j in sites if j!=b]
        q=arb_poly.from_roots(others)
        numerator=sum(q[2*i]*moments[i]*V**i for i in range(5))
        denominator=1
        for j in others:denominator*=b-j
        weights.append(numerator/denominator)
    assert all(w>0 for w in weights)
    current=[w.sqrt() for w in weights]
    previous=[arb(0)]*len(sites)
    prev_off=arb(0)
    beta=[arb(0)]
    for _ in range(len(sites)-1):
        residual=[j*c-prev_off*p for j,c,p in zip(sites,current,previous)]
        norm_squared=sum(x**2 for x in residual)
        off=norm_squared.sqrt()
        assert off>0
        beta.append(norm_squared)
        previous,current=current,[x/off for x in residual]
        prev_off=off
    ratio=(beta[9]-beta[8])/V
    assert 4<ratio<5
    print('k=5 certified 4 < (beta[9]-beta[8])/V < 5',flush=True)

if __name__=='__main__':
    certify_k5()
    for k in range(5,31):probe(k)
