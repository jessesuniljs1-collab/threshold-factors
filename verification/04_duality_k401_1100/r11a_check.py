"""Check the saved certificates and compare their holes with equilibrium mass."""
from ast import literal_eval
from fractions import Fraction as Rat
from pathlib import Path
from itertools import groupby
import sys

OUT = Path(__file__).resolve().parent
LIMIT = 10**24

def read_rows():
    rows = {}
    failures = []
    for path in sorted(OUT.glob('r11a_cert_*.txt')):
        for line in path.read_text(encoding='utf-8').splitlines():
            k, offsets, root, status, _ = line.split(maxsplit=4)
            k, root = int(k), int(root)
            offsets = tuple(map(int, offsets.split(',')))
            if status == 'FAIL':
                failures.append((k,path.name))
                continue
            assert status == 'PASS' and LIMIT < root < k*LIMIT
            assert offsets == tuple(sorted(set(offsets)))
            assert all(offset % 4 == 2*i % 4 and offset <= 2*i-4
                       for i,offset in enumerate(offsets))
            assert 2*k+k%2+offsets[0] > 0
            assert rows.setdefault(k,(offsets,root)) == (offsets,root)
    return rows, failures

def read_integer_rows():
    rows = {}
    for name in ('r10a_cert_401_402.txt', 'r10a_cert_403_610.txt'):
        for line in (OUT / name).read_text(encoding='utf-8').splitlines():
            k, offsets, root, status = line.split()
            assert status == 'PASS'
            key = int(k)
            assert key not in rows
            rows[key] = tuple(map(int, offsets.split(','))), int(root)
    assert set(rows) == set(range(401, 611))
    return rows


def read_extended_rows():
    rows = {}
    for path in sorted(OUT.glob('r12p_duality_*.txt')):
        for line in path.read_text(encoding='utf-8').splitlines():
            k, tail = line.split(maxsplit=1)
            offsets, tail = tail.split(']', 1)
            root, status, _ = tail.split(maxsplit=2)
            if status == 'PASS':
                key = int(k)
                assert key not in rows
                rows[key] = tuple(literal_eval(offsets + ']')), int(root)
    assert set(rows) == set(range(1001, 1101))
    return rows


def check_obstruction():
    nodes = [Rat(1,2), Rat(39,8), Rat(21)]
    # Gaussian moments of the squared variable at variance one.
    A = [3-(b+c)+b*c for b,c in
         [(nodes[1],nodes[2]),(nodes[0],nodes[2]),(nodes[0],nodes[1])]]
    masses = []
    poly = [Rat(0)]*3
    for i,t in enumerate(nodes):
        b,c = [v for v in nodes if v != t]
        masses.append(A[i]/((t-b)*(t-c)))
        for idx,v in enumerate([b*c,-(b+c),1]):
            poly[idx] += 2*t*A[i]*v
    assert min(masses)>0
    assert [sum(w*t**m for w,t in zip(masses,nodes))
            for m in range(4)] == [1,1,3,15]
    assert poly == [Rat(937755,128),Rat(-25227,64),Rat(33,8)]
    assert sum(v*48**m for m,v in enumerate(poly)) == -Rat(267525,128)
    print('Gaussian obstruction',masses,poly,'Q(sqrt(48)) = -267525/128')

def density(rows):
    import mpmath as mp
    mp.mp.dps=35
    d=mp.mpf('1.01618993533187537961111648892393933')
    c=mp.mpf('.98239062862609340225465374059900236')
    v=mp.mpf('.73122823726003406647310242828485395')
    ell=mp.mpf('.07945589727279712997107067853140564')
    m2=(c/d)**2
    n=1-m2
    a=1-mp.ellipe(m2)/mp.ellipk(m2)
    def deficit(x):
        if x<=c:return mp.mpf(0)
        b=min(d,x)
        psi=mp.asin(mp.sqrt(max(0,(1-(b/d)**2)/n)))
        def f(theta):
            s=mp.sqrt(1-n*mp.sin(theta)**2)
            return (b-d*s)*(s-a/s)
        return 4*d/(mp.pi*v)*mp.quad(f,[psi,mp.pi/2])+max(0,x-d)
    def compact(x):return mp.nstr(x,8)
    print('k holes observed_minus_expected_at_d inner_scaled outer_scaled cum_mass_errors')
    for k in [611,650,700,750,797,800,838,839,850,900,921,932,949,950,960,1000]:
        offsets,_=rows[k]
        h=len(offsets)
        base=2*k+k%2
        r=base-2+2*h
        low=mp.mpf(base+offsets[0])/(2*k)
        outer=mp.mpf(r)/(2*k)
        errors=[k*deficit(mp.mpf(base+o)/(2*k))-(i+mp.mpf('.5'))
                for i,o in enumerate(offsets)]
        print(k,h,*map(compact,[h-k*(d-1),k**(mp.mpf(2)/3)*(low-c),
                               k**(mp.mpf(2)/3)*(d-outer),
                               min(errors),max(errors)]))
    for parity in (0,1):
        residuals=[(mp.mpf(root)/LIMIT-v*k+ell*mp.log(k),k)
                   for k,(offsets,root) in rows.items() if k%2==parity]
        print('parity',parity,'remainder range',
              [(compact(x),k) for x,k in (min(residuals),max(residuals))])
    print('expected missing mass on [c,1]',compact(deficit(1)))

def main():
    rows,failures=read_rows()
    lo,hi=611,1000
    assert set(rows)==set(range(lo,hi+1)), sorted(set(range(lo,hi+1))-set(rows))
    assert all(k in rows for k,_ in failures)
    print('coverage',lo,hi,len(rows),'superseded failures',failures)
    for offsets,group in groupby(range(lo,hi+1),key=lambda k:rows[k][0]):
        keys=list(group)
        print(f'| {keys[0]}-{keys[-1]} | {", ".join(map(str,offsets))} |')
    for k in range(lo+1,hi+1):
        before, after = rows[k-1][0], rows[k][0]
        change = len(after)-len(before)
        assert change in (0,1)
        if change:
            assert after[-1] == 2*len(after)-6
        differences = [a-b for a,b in zip(after,before) if a!=b]
        assert differences in ([],[-4])
    check_obstruction()
    if '--density' in sys.argv:density(rows)

if __name__=='__main__':main()


