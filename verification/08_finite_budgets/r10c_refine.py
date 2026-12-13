"""Numerical reduction of certificate norms. Feed outputs to r8c_check."""
import numpy as np, sys,json,time
from scipy.optimize import linprog
from pathlib import Path
for n in map(int,sys.argv[1:]):
    path=Path(__file__).with_name(f'r10c_lp{n}.json')
    while not path.exists():time.sleep(2)
    rows=json.loads(path.read_text())
    out=[]
    for p,w in rows:
        if sum(w)>30*10**8:
            f=(np.arange(len(p))+.5)/n
            a=np.array([1 if c=='+' else -1 for c in p])*(-1)**np.arange(len(p))
            x=np.r_[np.arange(0,10,.04),np.arange(10,40,.12),np.arange(40,120,.4)]
            for _ in range(8):
                res=linprog(np.ones(len(p)),A_ub=np.cos(np.outer(x,f))*a,b_ub=x*x-7.04,method='highs')
                if not res.success:break
                w=list(map(int,np.rint(res.x*10**8)))
                y=np.arange(0,np.sqrt(sum(w)/1e8+8),.006)
                j=res.x>0
                b=y*y-np.cos(np.outer(y,f[j]))@(a[j]*res.x[j])
                if b.min()>7.01:break
                x=np.r_[x,y[(b<7.02)&(b<=np.roll(b,1))&(b<=np.roll(b,-1))]]
        out.append([p,w])
    path.write_text(json.dumps(out))
    print(n,max(sum(w) for p,w in out)/1e8,flush=True)


