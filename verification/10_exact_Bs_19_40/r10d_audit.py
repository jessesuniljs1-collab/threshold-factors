"""Read certificate JSON as plain data. Audit primitive normalization, cells,
modular irreducibility, active set shapes and the tiny s=2 numerical anomaly."""
from r10d_exact import fast_factors,fp,pos,cross,Q,R,Y,Path,S,json
from fractions import Fraction as F
import sys
import re
from math import gcd
assert __debug__
def decode(t,x):
    a=t.replace(' - ',' + -').split(' + ')
    c={}
    for v in a:
        match=re.fullmatch(r'(-?[0-9]+)(?:\*([yr])(?:\*\*([0-9]+))?)?',v)
        assert match,v
        k,var,e=match.groups()
        assert not var or var==str(x)
        i=int(e or bool(var))
        assert i not in c
        c[i]=int(k)
    assert gcd(*c.values())==1 and c[max(c)]>0
    return S.Poly.from_dict({(j,):v for j,v in c.items()},x,domain=S.ZZ)
def audit(degrees):
    rows=[]; total=0
    for s in degrees:
        path=Path(__file__).with_name(f'r10d_{s}.json')
        n,I,i,r,q,G,A,L,U,count=json.loads(path.read_text())
        assert n==s and sorted(set(I))==I and len(I)==s-1 and min(I)>0
        assert i is None or i in I and i+2 not in I
        for t,x,d in [(G,Y,q),(A,R,r)]:
            p=decode(t,x)
            assert fast_factors(fp(p))==[S.Poly.from_list(p.all_coeffs(),R,domain=S.ZZ)]
            l,h=Q(d)-Q(1,2*10**30),Q(d)+Q(1,2*10**30)
            if x==Y:
                l,h=l/(1-l),h/(1-h)
                assert Q(L)<l<h<Q(U)
            assert cross(p,l,h) and (pos(p.diff(),l,h) or pos(-p.diff(),l,h))
        total+=count
        rows.append(f'|[{s}]({path.name})|{r}|{q}|{p.degree()}|{i or "pure"}|{count}|')
    print(*rows,sep='\n')
    print(f'\nRecorded exterior rows: {total}.')
    x=json.loads(Path(__file__).with_name('r10d_real.txt').read_text(encoding='utf-16').splitlines()[1].split(' ',5)[5],parse_float=F)
    a,b=[w/(1-w) for w in x]
    u=4-a-b
    assert all(0<w<1 for w in x)
    assert u-2>F(9,10**10)
    print('s=2 excess',u-2)
if __name__=='__main__':
    audit(list(map(int,sys.argv[1:])) or range(19,41))
