"""Finite LP sanity check. No proof depends on floats."""
import numpy as np
from scipy.optimize import linprog,minimize
from scipy.signal import lfilter
from collections import Counter
from pathlib import Path
import json
old={s:(float(r),float(q)) for line in Path(__file__).with_name('r8d_run.txt').read_text(encoding='utf-16').splitlines() if line.startswith('[') for s,r,q,*_ in [json.loads(line)]}
def run(s):
    r,q=old.get(s,(2*s,.5))
    rng=np.random.default_rng(10100+s)
    j=np.arange(s+1)
    count=Counter()
    def gap(x):
        if np.max(abs(x))>=.975 or max(x)<-min(x):count['outside']+=1;return 1e5
        a=np.zeros(101);a[0]=1.
        for z in x:a=lfilter([1],[1,-z],a)
        rows=np.array([np.roll(a,i) for i in j]).T
        for i in j:rows[:i,i]=0
        rows/=np.maximum(abs(rows).max(axis=1,keepdims=True),1e-190)
        y=x/(1-x)
        u=j+y.sum()-r
        c=u*u+(y*(1+y)).sum()-r
        sol=linprog(c,A_ub=-rows,b_ub=np.zeros(len(a)),A_eq=[np.ones(s+1),u],b_eq=[1.,0.],bounds=(None,None),method='highs',options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
        count[sol.status]+=1
        return float(sol.fun) if sol.success else 1e5
    base=np.full(s,q)
    print(s,'split',*[gap(base+eps*np.linspace(-1,1,s)) for eps in [0,.0001,.001,.01,.1]],flush=True)
    for kind in ['near','signed','positive']:
        starts=[]
        for i in range(16):
            x=rng.uniform(.05,.86,s)
            if kind=='near':x=base+rng.normal(0,.025,s)
            if kind=='signed':x[0]=-rng.uniform(.01,.6);x[-1]=max(-x.min(),.56,x[-1])
            starts.append((gap(x),i,x))
        v,i,x=min(starts,key=lambda z:z[0])
        if v==1e5:print(kind,'no start');continue
        res=minimize(gap,x,method='Nelder-Mead',options={'maxiter':120,'fatol':1e-9,'xatol':1e-6})
        print(kind,v,res.success,res.nit,res.fun,res.x.tolist(),flush=True)
    print('counts',dict(count),flush=True)
for s in range(2,11):run(s)
