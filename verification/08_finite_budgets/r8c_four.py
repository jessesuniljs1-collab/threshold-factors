"""Numerical exploration of four modes with two contacts."""
import numpy as np
from scipy.optimize import differential_evolution
def attempt(z,show=False):
    w,l,t=z
    c,s=np.cos(t),np.sin(t)
    e=np.exp(-l*t)
    B,C=np.linalg.solve([[c-e,s],[-s+l*e,c]],[-1+e,-l*e])
    D=-1-B
    if show:print(w,l,t,B,C,D,B*B+C*C,C-l*D)
    if B*B+C*C>1 or C-l*D<0 or D>0:return 1
    M=[1+D/(1+l*w)**j+((B-1j*C)/(1-1j*w)**j).real for j in (1,2,3)]
    return 2*M[2]*M[0]/M[1]**2-1
for seed in (1,2):
    sol=differential_evolution(attempt,[(.5,2),(.01,10),(.05,2.5)],seed=seed,tol=1e-11)
    print(attempt(sol.x,True))

