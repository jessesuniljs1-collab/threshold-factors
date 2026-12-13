"""Check coverage, table, representative Pascal transforms and rational margins."""
from r10a_cert import out,translate
from fractions import Fraction as F
from math import comb,factorial
if not __debug__:raise RuntimeError('assertions required')
for n in range(17):
    for j in range(n+1):
        assert translate([int(i==j) for i in range(n+1)])==[comb(j,i) for i in range(n+1)]
def exp_lower(t):return sum(t**i/factorial(i) for i in range(40))
assert exp_lower(F(32,5))>601
assert F('.731')-4*F('6.4')/599>F('.688')
assert F('.732')+F('3.5')*F('6.4')/601<F('.770')
assert 8*F('.75')**2/F('.732')**2>F('8.39')
assert 7*F('.8')**2/(F('.732')*F('.770'))>F('7.94')
assert (F('.4')*599**3*120)>10*F(11,4)**9*6**4 and 599**3>120**4
assert 601**4*12>128000*F(11,4)**14 and 601**2>12**5
assert 2*(F(8,3)*F('1.75')+F('1.75')**2/601)/F('.731')<14
print('PASS transform examples and rational margins')
table={401:'-12,-6,0',405:'-12,-6,0,2',481:'-16,-6,0,2',497:'-16,-6,-4,2',
498:'-16,-6,-4,2,4',516:'-16,-10,-4,2,4',570:'-16,-10,-4,2,4,6',
595:'-16,-10,-4,-2,4,6',602:'-20,-10,-4,-2,4,6'}
lines=[]
for filename in ('r10a_cert_401_402.txt','r10a_cert_403_610.txt'):
    lines.extend((out/filename).read_text().splitlines())
assert len(lines)==210
for k,line in enumerate(lines,401):
    i,o,x,status=line.split()
    assert int(i)==k and status=='PASS' and 0<int(x)<k*10**24
    assert o==table[max(j for j in table if j<=k)]
print('PASS 210/210 table and coverage 401..610')
