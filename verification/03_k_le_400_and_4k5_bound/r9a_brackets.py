from concurrent.futures import ProcessPoolExecutor
from r9a_cert import verify
from r9a_bound import case
def check(k):
    verify(k,case(k),5*k+80,bracket_only=True)
    return k
if __name__=='__main__':
    with ProcessPoolExecutor(6) as pool:
        for k in pool.map(check,range(151,401)):print(k,'PASS',flush=True)
