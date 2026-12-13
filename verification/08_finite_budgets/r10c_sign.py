"""Generate sign leaves. Numerical search only. Run from workspace root."""
from pathlib import Path
import numpy as np,json,sys
from scipy.optimize import linprog
for n in map(int,sys.argv[1:]):
    m=2*n+5
    x=np.r_[np.arange(0,10.001,.04),np.arange(10.1,40,.1),np.arange(40,110,.4)]
    C=np.cos(np.outer(np.arange(m)+.5,x/n))
    leaves=[]
    def visit(p,k):
        if k==n-1:p+=p[-1]*(m-len(p))
        l=len(p)
        a=np.array([1 if j=='+' else -1 for j in p])*(-1)**np.arange(l)
        res=linprog(x*x,A_ub=-C[:l]*a[:,None],b_ub=np.full(l,.0001),A_eq=np.ones((1,len(x))),b_eq=[1],method='highs')
        assert res.success,(n,p,res.message)
        if l==m or res.fun>7.11:
            w=list(map(int,np.rint(-res.ineqlin.marginals*10**8)))
            leaves.append((p,w))
            return
        visit(p+('+' if p[-1]=='-' else '-'),k+1)
        visit(p+p[-1],k)
    visit('+',0)
    print(n,len(leaves),max(sum(w) for p,w in leaves)/1e8,flush=True)
    Path(__file__).with_name(f'r10c_lp{n}.json').write_text(json.dumps(leaves))


