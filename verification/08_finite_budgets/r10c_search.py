"""Numerical search for witnesses, verification is separate."""
import numpy as np,json
from scipy.linalg import eigh
from scipy.optimize import minimize
from pathlib import Path
out={}
last=[9,5]
for n in range(51,61,2):
    a=np.arange(n//2+1)
    def fun(x,vec=False):
        b,w=x
        z=1/(b+1j*w*(a[:,None]-a))
        v,u=eigh(z*(1-2*z+2*z*z),z)
        if vec:return [[round(t.real*10**11),round(t.imag*10**11)] for t in u[:,0]]
        return v[0]
    vals=[]
    for start in ([2+3*np.log(n/3),6.3-4*(3/n)**.5],[2.71,2.81] if n==3 else last,*[[2+2.6*np.log(n/3),w] for w in (3.1,3.6,4,4.3,4.6,4.85,5.1,5.4,5.65,5.9,6.2,6.6)]):
        r=minimize(fun,start,method='Nelder-Mead',options={'xatol':1e-8,'maxiter':600})
        print(n,r.success,r.fun/(1-r.fun),r.x,flush=True)
        vals.append((r.fun,r.x))
    last=min(vals,key=lambda item:item[0])[1]
    out[n]=[round(last[0]*10**10),round(last[1]*10**10),fun(last,True)]
Path(__file__).with_name('r10c_upper.json').write_text(json.dumps(out))


