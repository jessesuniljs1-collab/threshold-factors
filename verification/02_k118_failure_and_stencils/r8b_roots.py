"""Private 8B. Integer coefficients, high precision Newton, exact decimal brackets."""
from pathlib import Path
from math import prod
import re
import sys
import mpmath as mp

def polynomial(k):
    p=[1]
    for j in range(2-k%2,2*k,2):
        p=[x-j*j*y for x,y in zip([0]+p,p+[0])]
    return [c*prod(range(1,2*(i+1-k%2),2)) for i,c in enumerate(p)]

def sign(p,x,d):
    y=p[-1]
    for i,c in enumerate(p[-2::-1],1):
        y=y*x+c*10**(d*i)
    return (y>0)-(y<0)

def roots(keys):
    d=65
    here = Path(__file__).resolve().parent
    old = (next(here.parent.glob('01_*')) / 'r7cert_extend_2_60.txt').read_text(encoding='utf-8')
    saved = dict(line.split() for line in here.joinpath('r8b_roots.txt').read_text(encoding='utf-8').splitlines())
    known={int(i):s for i,s in re.findall(r'k=(\d+) PASS gamma=([\d.]+)',old)}
    assert set(known)==set(range(2,61))
    for k in keys:
        assert 2 <= k <= 300
        p=polynomial(k)
        mp.mp.dps=110+k
        v=mp.mpf('0.72986853515')*k+mp.mpf('0.268' if k%2 else '-0.128')
        q=list(map(mp.mpf,p[::-1]))
        for _ in range(12):
            y,dy=mp.polyval(q,v,derivative=True)
            v-=y/dy
            if abs(y/dy)<mp.mpf('1e-75'):break
        z=int(v*10**d)
        assert sign(p,z-1,d)<0<sign(p,z+1,d),k
        s=str(z)
        s=s[:-d]+'.'+s[-d:]
        if k in known: assert s.startswith(known[k]),(k,s,known[k])
        assert s == saved[str(k)], (k, s, saved[str(k)])
        print(k, s, 'PASS')

if __name__=='__main__':
    assert __debug__
    roots(list(map(int, sys.argv[1:])) or range(2,301))
