"""Exact two-sided bound via a rational step density. No third party packages."""
from math import pi,sin,cos,sqrt
from functools import lru_cache
if not __debug__: raise RuntimeError('assertions required')
N=128
D=1000000
v=731228
def proposal():
    a,b=.98239062862614,1.0161899353318362
    V=.73122823726
    C=2-2*(a*a+b*b)/V
    t=lambda x:sqrt(a*a+(b*b-a*a)*sin(x)**2)
    L=65536
    s=0
    T=[]
    for i in range(L):
        u=t((i+.5)*pi/(2*L))
        z=s+(4*u*u/V+C)/(2*u*L)
        if len(T)<N and z>=(len(T)+.5)/N:
            T.append(round(D*t((i+((len(T)+.5)/N-s)/(z-s))*pi/(2*L))))
        s=z
    for j in range(abs(N*D-sum(T))):
        T[j%N]+=1 if sum(T)<N*D else -1
    return T
T=proposal()
assert len(T)==N and len(set(T))==N and sum(T)==N*D and 980000<min(T)<max(T)<1020000
print(T)
S=10**20
def series(p,q,alt=False):
    assert 0<=3*p<=q
    x=S*p//q
    z=x
    a=0
    for i in range(24):
        a+=(-1 if alt and i%2 else 1)*(z//(2*i+1))
        z=z*p*p//(q*q)
    return a
L2=2*series(1,3)
@lru_cache(None)
def ln(p,q):
    e=0
    while p<q:p*=2;e-=1
    while p>=2*q:q*=2;e+=1
    assert abs(e)<30
    return e*L2+2*series(p-q,p+q)
def f(i):return i*ln(abs(i),D) if i else 0
P=16*series(1,5,True)-4*series(1,239,True)
def B(y):
    AT=[P//4+series(t-y,t+y,True) for t in T]
    val=sum(t*ln(t*t+y*y,D*D)+2*y*u for t,u in zip(T,AT))//(D*N)+2*S*y*y//(D*v)-2*P*y//D
    der=2*sum(AT)//N+4*S*y//v-2*P
    return val,der
lo,dl=B(826900)
hi,dh=B(827000)
print('B+2 and derivatives scaled by 1e20',lo,hi,dl,dh)
assert -S//1000<dl<-10**10 and dh>10**10
def R(i):
    return sum(f(i+t)-f(i-t) for t in T)//(D*N)-2*S*i*i//(D*v)
m=max((R(i),i) for i in range(min(T),1030001))
print('max grid R+2 scaled',m,'margin',lo-m[0])
assert lo-m[0]>S//2000000
assert ln(1030000+max(T),1030000-max(T))<4*S*1030000//v-10**10

v=731229
lo,dl=B(826900)
hi,dh=B(827000)
assert -S//1000<dl<-10**10 and dh>10**10
assert sum(ln(975000+t,t-975000) for t in T)//N < 4*S*975000//v-10**10
m=min((R(i),i) for i in range(975000,max(T)+1))
print('min grid R+2 scaled',m,'margin',m[0]-lo)
assert m[0]-lo>S//2000000


