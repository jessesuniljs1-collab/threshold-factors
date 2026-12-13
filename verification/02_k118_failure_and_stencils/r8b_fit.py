"""Private 8B. Compare analytic saddle coefficients to unconstrained fits."""
from pathlib import Path
import mpmath as m
m.mp.dps=85
a,b,v=m.findroot(lambda a,b,v:(v*a-2*m.coth(a),v*b+2*m.cot(b),
    v*(a*a+b*b)/2-2*m.log(m.sinh(a)/m.sin(b))),(2.8,2.3,.73))
P,N=a*a/2,-b*b/2
def L(w):
    return m.re(m.sqrt(2*w)/m.sinh(m.sqrt(2*w)))
def f(w):
    return v*w+2*m.log(L(w))-m.log(abs(w))
def h(w):return m.diff(f,w,2)
def show(*xs):print(*(m.nstr(x,28) for x in xs))
show(a,b,v,2*v,2/v)
data={int(k):m.mpf(x) for k,x in (line.split() for line in Path(__file__).with_name('r8b_roots.txt').read_text().splitlines())}
for r in (1,0):
    def A(w):return (L(w)/abs(w))**r
    beta=m.log(A(N)*m.sqrt(h(P))/(A(P)*m.sqrt(h(N))))/(P-N)
    def B(w):return m.exp(beta*w)*A(w)
    def c(w):
        H=h(w)
        t=m.diff(f,w,3)
        return (-m.diff(B,w,2)/(2*B(w)*H)+t*m.diff(B,w)/(2*B(w)*H**2)
                +m.diff(f,w,4)/(8*H**2)-5*t*t/(24*H**3))
    d=(c(N)-c(P))/(P-N)
    print('parity',r,'beta and d')
    show(beta,d)
    for end in (60-r,300-r):
        ks=range(end,end-81,-8) if end>60 else range(end,end-33,-4)
        fit=m.lu_solve(m.matrix([[m.mpf(k)**(-j) for j in range(len(ks))] for k in ks]),m.matrix([data[k]/k for k in ks]))
        print('end',end,'fit alpha beta d e f')
        show(*list(fit)[:5])
        print('errors alpha beta d, raw two-step difference, scaled remainder')
        show(fit[0]-v,fit[1]-beta,fit[2]-d,data[end]-data[end-2],end**2*(data[end]-end*v-beta-d/end))
