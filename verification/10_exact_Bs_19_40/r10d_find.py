from x1upper import *
from pathlib import Path
data={s:w for j in (6,26,34,38) for s,w,*_ in map(json.loads,Path(__file__).with_name(f"x1bounds{j}.jsonl").read_text().splitlines())}
def hull(s,y,r,p,t):
    left=right=None
    for _ in range(50):
        g,p,it,(z,m,a)=optimize(s-1,y,t,p)
        if F(m,z)<r:left=(p,z,m,a)
        else:right=(p,z,m,a)
        if left and right:
            I,Z,M,A=left; K,z,m,a=right
            b=F(A*z-a*Z,2*(M*z-m*Z))
            if b==t:
                return float(g-r-(r-t)**2),I,K,t
            t=b
        else:t=t.limit_denominator(10**6)+(F(1,5) if left else -F(1,5))
    raise ValueError(s,y)
def run(s):
    I,u,v=data[s]; r=lower(data[s]); y=F(u,v)
    best=(float(r),y,I,I,r+1)
    for step in [0.002,0.00025,0.00003,0.000004,0.0000005,0.00000005,0.000000005]:
        c=best[1]
        for j in [0]+[sign*k for k in range(1,12) for sign in (-1,1)]:
            y=c+j*F(str(step))
            x=best[0]; A=best[2];t=best[-1].limit_denominator(10**6)
            for _ in range(10):
                gap,A,B,t=hull(s,y,F(x),A,t)
                if gap>1e-10 and x==best[0]:break
                if abs(gap)<1e-11:
                    if x>best[0]:best=x,y,A,B,t
                    break
                x-=gap/(2*float(t)-2*x-1)
    r,c,I,K,t=best
    print(json.dumps([s,r,float(c),I,K]),flush=True)
if __name__=='__main__':
 for s in map(int,sys.argv[1:]):run(s)
