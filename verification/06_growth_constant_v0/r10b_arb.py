"""Private 10B. python -B, assertions enabled. Proposals only from mpmath."""
import mpmath as mp
from flint import arb,acb,ctx
assert __debug__
ctx.dps=160
mp.mp.dps=145
def values(m,u,A=False):
    q=m*m
    n=1-q
    if A:
        K=acb(q).elliptic_k().real
        E=acb(q).elliptic_e().real
        pi=arb.pi()
    else:
        K,E,pi=mp.ellipk(q),mp.ellipe(q),mp.pi
    a=1-E/K
    J=1+q-2*a
    d=2/(K*J)
    c=m*d
    v=2*d/K
    C=u.cosh() if A else mp.cosh(u)
    S=u.sinh() if A else mp.sinh(u)
    y2=d*d*(n*C-1-q)/2
    y=y2.sqrt() if A else mp.sqrt(y2)
    t=y/c
    if A:
        phi=acb(t.atan())
        F=acb.elliptic_f(phi,n).real
        Ei=acb.elliptic_e_inc(phi,n).real
        D=((1+q*t*t)/(1+t*t)).sqrt()
    else:
        phi=mp.atan(t)
        F=mp.ellipf(phi,n)
        Ei=mp.ellipe(phi,n)
        D=mp.sqrt((1+q*t*t)/(1+t*t))
    T=d*d*n*S/2
    return n*S-J*u, 2*K*(t*D-Ei+a*F)-pi, v,c,d,y,m,u,v*v/(4*T)
m,u=mp.findroot(lambda x,z:values(x,z)[:2],(.967,4.6))
def dec(x):return mp.nstr(x,140)
def ball(x,r):return arb(dec(x)+' +/- 1e-'+str(r))
def bracket(x,r):return [arb(dec(x))+s*arb('1e-'+str(r)) for s in (-1,1)]
if __name__=='__main__':
    signs=[]
    for x in bracket(m,108):
        z=mp.findroot(lambda z:values(mp.mpf(x.mid().str(136,radius=False)),z)[0],u)
        l,h=bracket(z,122)
        assert values(x,l,True)[0]<0<values(x,h,True)[0]
        g=values(x,ball(z,121),True)[1]
        print('stationary residual',g)
        signs.append(g)
    assert signs[0]*signs[1]<0
    X=ball(m,107)
    l,h=bracket(u,101)
    assert values(X,l,True)[0]<0<values(X,h,True)[0]
    _,_,v,c,d,y,M,U,L=values(X,ball(u,100),True)
    assert y*y>v/2 and v>arb('0.731228') and v<arb('0.731229')
    for name,x in zip('v c d y m u L'.split(),(v,c,d,y,M,U,L)):
        assert x.rad()<arb('1e-90')
        print(name,x.str(87))
