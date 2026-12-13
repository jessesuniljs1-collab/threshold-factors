"""Integer pivot search. Negative mass at a retained site suggests replacing
it with the nearest missing site on the side dictated by pair parity."""
import sys,traceback
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
sys.path.insert(0, str(next(Path(__file__).resolve().parents[1].glob('06_*'))))
from r9b_cert import run
out=Path(__file__).resolve().parent
def search(k,o):
    b=2*k+k%2
    log=[]
    try:
        for _ in range(40):
            H=[b+i for i in o]
            _,bad,_=run(k,H,False)
            log.append((o,[i-b for i in bad]))
            if not bad:return o,log
            j=bad[0]
            n=(b-2+2*len(H)-j)//2-sum(i>j for i in H)
            m=j+(2 if n%2 else -2)
            while m not in H and m<b+2*len(H) and m>0:m+=2 if n%2 else -2
            assert m>0
            H.append(j)
            if m in H:H.remove(m)
            while b-2+2*len(H) in H:H.remove(b-2+2*len(H))
            o=sorted(i-b for i in H)
    except Exception:log.append(traceback.format_exc())
    return None,log
def block(t):
    start,end=t
    o=[-12,-6,0]
    with (out/f'r10a_search_{start}.txt').open('w') as f:
        for k in range(start,end):
            new,log=search(k,o)
            print(k,','.join(map(str,new)) if new else 'FAIL',repr(log),file=f,flush=True)
            if new:o=new
if __name__=='__main__':
    with ProcessPoolExecutor(6) as pool:list(pool.map(block,[(i,i+35) for i in range(401,611,35)]))
