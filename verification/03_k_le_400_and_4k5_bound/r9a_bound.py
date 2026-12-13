"""Exact additional endpoint checks, using the certified stencils."""
from math import prod
if not __debug__:raise RuntimeError('assertions required')
def gaps(k):
    for end,g in [(117,()),(233,(2,)),(235,(6,)),(320,(6,0)),(360,(6,0,-2)),(381,(10,0,-2)),(400,(10,4,-2))]:
        if k<=end:return g
def case(k):
    a=k%2
    r=2*k-2+a
    return [r-i for i in gaps(k)]
if __name__=='__main__':
    for k in range(2,401):
        a=k%2
        holes=case(k)
        p=[1]
        for j in range(2-a,2*k-1+a+2*len(holes),2):
            if j not in holes:p=[v-j*j*u for u,v in zip(p+[0],[0]+p)]
        assert len(p)==k+a and p[0]<0
        g=[c*prod(range(1,2*(i+1-a),2)) for i,c in enumerate(p)]
        u,v=(5,6) if k==3 else (4,5)
        assert sum(c*(u*k)**i*v**(len(p)-1-i) for i,c in enumerate(g))>0,k
    print('2..400 PASS at 4k/5 except k=3 at 5k/6')

