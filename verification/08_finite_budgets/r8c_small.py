"""Exchange search for small-budget dual weights. Numerical only."""
import numpy as np, sys,json
from scipy.optimize import linprog
from pathlib import Path
for n in range(3,13):
    path=Path(__file__).with_name(f'r8c_lp{n}.json')
    out=[]
    for p,w in json.loads(path.read_text()):
        f=(np.arange(len(p))+.5)/n
        a=np.array([1 if c=='+' else -1 for c in p])*(-1)**np.arange(len(p))
        x=np.r_[np.arange(0,12,.025),np.arange(12,60,.12)]
        for _ in range(6):
            res=linprog(x*x,A_ub=-a[:,None]*np.cos(np.outer(f,x)),b_ub=np.full(len(p),.000001),A_eq=np.ones((1,len(x))),b_eq=[1],method='highs')
            if not res.success:break
            t=-res.ineqlin.marginals
            w=list(map(int,np.rint(t*10**8)))
            y=np.arange(0,np.sqrt(sum(w)/1e8+9),.002)
            j=t>0
            b=y*y-np.cos(np.outer(y,f[j]))@(a[j]*t[j])
            if b.min()>res.fun-.0002:break
            x=np.r_[x,y[(b<res.fun)&(b<=np.roll(b,1))&(b<=np.roll(b,-1))]]
        out.append([p,w])
    path.write_text(json.dumps(out))
    print(n,max(sum(w) for p,w in out)/1e8,flush=True)

