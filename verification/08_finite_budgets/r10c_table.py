from pathlib import Path
import json
from r8c_check import check
from r8c_table import harmonic,upper4
from fractions import Fraction as Q
P=Path(__file__).parent
def table():
    data=json.loads((P/'r8c_harmonic.json').read_text())
    data.update(json.loads((P/'r10c_upper.json').read_text()))
    U={1:Q(1),2:Q(1,2),4:upper4()}
    for n in range(3,61,2):
        v=harmonic(n,data[str(n)])
        assert 0<v<1
        U[n]=v
        if n>3:U[n+1]=v/(1+v)
    return U
if __name__=='__main__':
    for n in range(3,51):
        z=check(n)
        print(n,z,flush=True)
        assert z>=([0,0,0,442,529,579,624,654,682,702,722,736]+[742]*39)[n]*10**6
    for n,u in sorted(table().items()):
        print(n,-(-u*10**13//1),float(n*n*u))
