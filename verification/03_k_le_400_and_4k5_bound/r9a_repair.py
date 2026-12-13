from r9a_cert import verify
import sys
from concurrent.futures import ProcessPoolExecutor
def run(k):
    r=2*k-2+k%2
    for gaps in [[6,0,-2],[10,0,-2],[10,4,-2]] if k>300 else [[6]]:
        holes=[r-i for i in gaps]
        try:
            verify(k,holes,5*k+80,True)
            verify(k,holes,5*k+80)
            return
        except AssertionError as e:
            print(k,holes,'REJECT',e,flush=True)
    print(k,'OPEN',flush=True)
if __name__=='__main__':
    with ProcessPoolExecutor(8) as pool:
        list(pool.map(run,[234,235]+list(range(321,382))))

