"""Numerical proposal only. Global certificate generation via 10D."""
import argparse
import sys,json,traceback
sys.set_int_max_str_digits(100000)
from pathlib import Path
from x1search import scan
from r10d_find import hull,lower,F
from concurrent.futures import ProcessPoolExecutor
def propose(s):
    seed=scan(s)
    I,u,v=seed
    seed_radius=lower(seed)
    best=(float(seed_radius),F(u,v),I,I,seed_radius+1)
    for step in ['.01','.002','.00025','.00003','.000004','.0000005','.00000005']:
        c=best[1]
        for j in [0]+[sign*k for k in range(1,12) for sign in (-1,1)]:
            y=c+j*F(step)
            x=best[0]; A=best[2];t=best[-1].limit_denominator(10**6)
            for _ in range(10):
                gap,A,B,t=hull(s,y,F(x),A,t)
                if gap>1e-10 and x==best[0]:break
                if abs(gap)<1e-11:
                    if x>best[0]:best=x,y,A,B,t
                    break
                x-=gap/(2*float(t)-2*x-1)
    r,c,I,K,t=best
    print('proposal',s,r,float(c),set(I)-set(K),set(K)-set(I),flush=True)
    if r-float(seed_radius)<1e-6:
        I,u,v=seed
        return str(float(F(u,v))),I,I
    return str(float(c)),I,K
def run(s):
    try:
        path=Path(__file__).with_name(f'r11d_{s}.json')
        if path.exists():return
        mid,I,K=propose(s)
        import r11d_exact as ex
        ex.data[s]=I,1,1
        ex.candidates[s]=ex.Q(mid),tuple(I),tuple(K)
        ans=ex.solve(s)
        partial = path.with_suffix(".tmp")
        partial.write_text(json.dumps(ans), encoding="ascii")
        partial.replace(path)
        print('done',s,ans[3],ans[-1],flush=True)
        ex.moments.cache_clear()
    except Exception:
        traceback.print_exc()
        return s
if __name__=='__main__':
    if not __debug__: raise RuntimeError()
    parser = argparse.ArgumentParser()
    parser.add_argument("s", nargs="+", type=int)
    parser.add_argument("--workers", type=int, choices=range(1, 7), default=6)
    args = parser.parse_args()
    with ProcessPoolExecutor(args.workers) as pool:
        failed = list(filter(None, pool.map(run, args.s)))
    print("failed", failed)
    raise SystemExit(bool(failed))


