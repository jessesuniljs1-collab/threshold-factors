from pathlib import Path
import json
from r8d_exact import data
here=Path(__file__).resolve().parent
rows=[json.loads(l) for l in (here/'r8d_run.txt').read_text(encoding='utf-16').splitlines() if l.startswith('[')]
assert [x[0] for x in rows]==list(range(6,19))
out=['# Round 8D | Exact radii and reproducibility record','',
'The historical run reported a pass for all 13 degrees. Each decimal is rounded to 30 places. See the exact-radius appendix of [the paper](../../paper/threshold-factors.pdf). The local column gives a closed interval in y. The final column records the historical number of exterior rows.','',
'| s | B_s | q | local | rows |','|---:|---:|---:|---|---:|']
for s,r,q,g,p,l,u,n in rows:out.append(f'| {s} | {r} | {q} | [{l}, {u}] | {n} |')
out+=['','## [computer-assisted proof] Exact laws and primitive minimal polynomials','',
'Use the unique root within half a unit of the last displayed place of r. For y use the root near q/(1-q) specified in the proof. I lists the roots of the first monic tail. At 9 and 13 mix its normalized law with the normalized law for K to match the mean. All other cases use I alone. Every atom at zero has mass zero. Expressions use Python exponentiation.','']
for s,r,q,g,p,l,u,n in rows:
    I=data[s][0]
    out += [f'### s = {s}', '',f'I = {I}']
    if s in [9,13]:
        i={9:10,13:19}[s]
        out.append(f'K = {sorted(set(I)-{i}|{i+2})}')
    out+=['','```',g,p,'```','']
print('\n'.join(out))
