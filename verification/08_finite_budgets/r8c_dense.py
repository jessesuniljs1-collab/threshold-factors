"""Numerical search for witnesses, verification is separate."""
import numpy as np,json
from scipy.linalg import eigh
from scipy.optimize import minimize
from pathlib import Path
out={}
for n in range(43,51,2):
    a=np.arange(n//2+1)
    def fun(x,vec=False):
        b,w=x
        z=1/(b+1j*w*(a[:,None]-a))
        v,u=eigh(z*(1-2*z+2*z*z),z)
        if vec:return [[round(t.real*10**11),round(t.imag*10**11)] for t in u[:,0]]
        return v[0]
    vals=[]
    for start in ([2+3*np.log(n/3),6.3-4*(3/n)**.5],[2.71,2.81] if n==3 else [9,5],*[[b,w] for b in (7,9,11) for w in np.arange(4.5,5.81,.05)]):
        r=minimize(fun,start,method='Nelder-Mead',options={'initial_simplex':[start,np.array(start)+[.15,0],np.array(start)+[0,.015]],'xatol':1e-6,'maxiter':300})
        print(n,r.success,r.fun/(1-r.fun),r.x,flush=True)
        vals.append((r.fun,r.x))
    last=min(vals,key=lambda item:item[0])[1]
    out[n]=[round(last[0]*10**10),round(last[1]*10**10),fun(last,True)]
Path(__file__).with_name('r8c_dense.json').write_text(json.dumps(out))

