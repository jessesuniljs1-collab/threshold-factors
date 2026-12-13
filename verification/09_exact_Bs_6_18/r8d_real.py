"""Numerical relaxation for D. Run with python -B."""
import numpy as np
from scipy.optimize import linprog, minimize
from scipy.signal import lfilter
from collections import Counter
def run(s,r,q):
    rng=np.random.default_rng(800+s)
    counts=Counter()
    j=np.arange(s+1)
    def gap(x):
        x=np.asarray(x)
        if abs(x).max()>.90 or x.max() < -x.min():return 1e3
        # Common reciprocal denominator series (no partial fractions)
        a=np.zeros(161)
        a[0]=1
        for w in x:a=lfilter([1],[1,-w],a)
        rows=np.zeros((len(a),s+1))
        for i in j:rows[i:,i]=a[:len(a)-i]
        rows/=np.maximum(1e-200,abs(rows).max(axis=1,keepdims=True))
        y=x/(1-x)
        u=j+y.sum()-r
        c=u*u+(y*(1+y)).sum()-r
        ans=linprog(c,A_ub=-rows,b_ub=np.zeros(len(rows)),A_eq=[np.ones(s+1),u],b_eq=[1,0],bounds=(None,None),method='highs')
        counts[ans.status]+=1
        return ans.fun if ans.success else 1e3
    base=np.full(s,q)
    print(s,'baseline',gap(base),'splits',[(eps,gap(base+eps*np.linspace(-1,1,s))) for eps in (.0001,.001,.01,.1)],flush=True)
    for mode in ['positive','signed','zero','near']:
        xs=[]
        for _ in range(180):
            if mode=='near':x=base+rng.normal(size=s)*10**rng.uniform(-3,-.7)
            else:
                x=rng.uniform(-.7 if mode=='signed' else .12,.78,s)
                if mode=='zero':x[0]=0
                if mode=='signed':
                    x[0]=-rng.uniform(.01,.6)
                    x[-1]=max(-x.min(),x.max(),.52)
            xs.append((gap(x),x))
        xs.sort(key=lambda a:a[0])
        print(mode,'best sample',xs[0][0],'unusable',sum(v==1e3 for v,x in xs),flush=True)
        for v,x in xs[:3]:
            if v==1e3:continue
            res=minimize(gap,x,method='Nelder-Mead',options=dict(maxiter=450,xatol=1e-7,fatol=1e-10))
            print(mode,res.success,res.nit,res.fun,np.round(res.x,7).tolist(),flush=True)
    print('LP statuses',counts,flush=True)
if __name__=='__main__':
    run(6,12.762396847480516,.5076972570821992)
    run(7,15.,.5)
    run(8,17.67155571046591,.5139840168503612)
