from pathlib import Path
import re
base=Path(__file__).resolve().parent
seen={}
for name in ('r9a_log.txt','r9a_repair.txt'):
    b=(base/name).read_bytes()
    for line in b.decode('utf-16' if b.startswith(b'\xff\xfe') else 'utf-8-sig').splitlines():
        if line.endswith('PASS'):
            k,*holes,bits=map(int,re.findall(r'\d+',line))
            assert k not in seen and bits==5*k+80
            seen[k]=[2*k-2+k%2-j for j in holes]
assert sorted(seen)==list(range(151,401))
for k in sorted(seen):
    if seen[k]!=seen.get(k-1):print(k,seen[k])
from r9a_bound import case
for k,gaps in seen.items():
    assert [2*k-2+k%2-g for g in gaps]==case(k)
b=(base/'r9a_brackets.txt').read_bytes()
assert b.decode('utf-16' if b.startswith(b'\xff\xfe') else 'utf-8-sig').splitlines()==[f'{k} PASS' for k in range(151,401)]
print('All 250 cases match the bracket run.')
