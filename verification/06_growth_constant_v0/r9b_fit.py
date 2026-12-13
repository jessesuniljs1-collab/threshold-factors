"""Numerical equilibrium candidate and least squares, standard library only."""
from math import pi,sin,cos,sqrt,log,atan,atanh,fsum
from pathlib import Path
def linear(A,b):
    M=[r+[v] for r,v in zip(A,b)]
    for i in range(len(M)):
        k=max(range(i,len(M)),key=lambda k:abs(M[k][i]))
        M[i],M[k]=M[k],M[i]
        M[i]=[x/M[i][i] for x in M[i]]
        for j in range(len(M)):
            if j!=i:M[j]=[x-M[j][i]*y for x,y in zip(M[j],M[i])]
    return [r[-1] for r in M]
def eq(z,N):
    c,d,v,y=z
    C=2-2*(c*c+d*d)/v
    def row(i):
        th=pi*(i+.5)/(2*N)
        t=sqrt(c*c+(d*d-c*c)*sin(th)**2)
        w=(4*t*t/v+C)/(2*t)
        # subtract endpoint value of multiplier of log(cos), add exact mean
        wd=(4*d*d/v+C)/(2*d)
        L=log(d*d-c*c)+2*log(cos(th))
        L0=log((d*d-c*c)/4)
        return (w,2*w*log(d+t)-(w-wd)*L-wd*L0,
                w*2*atan(t/y),
                w*(t*log(y*y+t*t)+2*y*atan(t/y))-(w*t-wd*d)*L-wd*d*L0)
    a,b,e,f=[fsum(col)/N for col in zip(*(row(i) for i in range(N)))]
    return [a-1,b-4*d/v,e+4*y/v-2*pi,f+2*(y*y-d*d)/v-2*pi*y]
def solve(N):
    z=[.984,1.016,.7304,.825]
    for _ in range(8):
        f=eq(z,N)
        A=[[(u-v)/1e-7 for u,v in zip(eq([x+1e-7*(i==j) for i,x in enumerate(z)],N),f)] for j in range(4)]
        z=[x-y for x,y in zip(z,linear(list(map(list,zip(*A))),f))]
    print('band',N,z,eq(z,N))
    return z
def fit(X,Y):
    return linear([[fsum(x*y for x,y in zip(a,b)) for a in X] for b in X],[fsum(x*y for x,y in zip(a,Y)) for a in X])
if __name__=='__main__':
    for n in (128,512,2048):c,d,v,y=solve(n)
    alpha=.7298685351508951
    for r in (1,2):
        x=.83 if r==1 else .99
        for _ in range(10):x-=(atanh(x)-r*x/alpha)/(1/(1-x*x)-r/alpha)
        print('minimum',r,x)
    p=Path(__file__).resolve().parent
    vals={}
    for line in (p/'r9b_pass.txt').read_text().splitlines():
        k,h,x,flag,*_=line.split()
        assert flag=='PASS' and int(k) not in vals
        vals[int(k)]=int(x)/10**24
    assert set(vals)==set(range(118,401))
    for lo in (118,151,200,236,275,321,340,361,382):
        K=list(range(lo,401))
        Y=[vals[k] for k in K]
        X=[K,[1-k%2 for k in K],[k%2 for k in K]]
        a,b0,b1=fit(X,Y)
        err=[vals[k]-a*k-[b0,b1][k%2] for k in K]
        print('fit',lo,a,b0,b1,max(map(abs,err)))
    for k in (118,119,150,200,233,234,236,250,300,320,321,360,361,381,382,399,400):
        central=alpha*k+[-.1287324114227727,.2676619502215755][k%2]+[.00396125920056792,.003141954001724652][k%2]/k+[.00121538605877,-.00081596326259][k%2]/k**2
        print(k,vals[k],vals[k]-central,vals[k]-v*k)
