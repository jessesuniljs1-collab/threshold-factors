from r9b_cert import run
from pathlib import Path
import sys
assert __debug__
for arg in sys.argv[1:]:
    k,*offsets=map(int,arg.split(','))
    H=[2*k+k%2+i for i in offsets]
    x,bad,z=run(k,H)
    assert x==z
    print(k,offsets,x,bad or 'PASS',flush=True)
