"""Run with python -B. Table values rounded upwards, b values exact."""
from r10c_table import table,Q
from r10c_check import check
import numpy as np
assert __debug__
U=table()
assert check(60)>=700000000
B=[0,0,0,442,529,579,624,654,682,702,722,736]+[742]*39
def fmt(x):
    z=-(-x*10**13//1)
    return f'{z//10**13}.{z%10**13:013d}'
for n in range(1,61):
    v=U[n]
    assert n*n*v<=1+Q(52,n)
    b=('-' if n<3 else str(Q(B[n],100)) if n<=50 else str(Q(7*n*n,3600)))
    print(f'| {n} | {b} | {fmt(v)} | {fmt(v*n*n)} |')
for i in (31,32):
    n=np.arange(i,61,2,dtype=float)
    y=np.array([float(U[int(k)]*int(k)**2)-1 for k in n])
    for X in ([1/n],[1/n,n**-2],[1/np.sqrt(n)]):
        c=np.linalg.lstsq(np.array(X).T,y,rcond=None)[0]
        print(c,np.max(abs(y-c@X)))
