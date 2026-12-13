"""Check transition table, exact signs, numerical ratios and differences."""
from r9b_cert import run
from pathlib import Path
P=Path(__file__).resolve().parent
roots={}
for line in (P/'r9b_pass.txt').read_text().splitlines():
    i,h,x,flag,*_=line.split()
    k=int(i)
    assert flag=='PASS' and k not in roots
    assert h==('-4' if k<=233 else '-8' if k<=235 else '-8,-2' if k<=320 else '-8,-2,0' if k<=360 else '-12,-2,0' if k<=381 else '-12,-6,0')
    roots[k]=int(x)
assert sorted(roots)==list(range(118,401))
for k in [114,115,116,117,118,119,120,121,150,200,250,300,350,400]:
    e=[]
    x,bad,y=run(k,[],False,e)
    assert x==y
    assert (2*k+k%2-4 in bad)==(k>=118)
    print(k,x,roots.get(k,x)-x,bad,'ratios',*[round(r,7) for j,r in e])
