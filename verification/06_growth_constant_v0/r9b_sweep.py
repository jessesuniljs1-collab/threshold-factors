from r9b_cert import run
from concurrent.futures import ProcessPoolExecutor
import sys,traceback
from pathlib import Path
def job(k):
    base=2*k+k%2
    patterns=[[-4],[-8],[-8,-2],[-8,-2,0],[-12,-2,0],[-12,-6,0]]
    guess=0 if k<234 else 1 if k<236 else 2 if k<321 else 3 if k<365 else 4 if k<383 else 5
    log=[]
    try:
        for o in sorted(patterns,key=lambda x:abs(patterns.index(x)-guess)):
            H=[base+i for i in o]
            if (320<=k<=385) and (bad:=run(k,H,False)[1]):
                log.append((o,bad))
                continue
            x,bad,y=run(k,H)
            if bad:
                log.append((o,bad))
                continue
            assert x==y
            return k,str(k)+' '+','.join(map(str,o))+' '+str(x)+' PASS '+repr(log)
    except Exception:
        log.append(traceback.format_exc())
    return k,str(k)+' FAIL '+repr(log)
if __name__=='__main__':
    path=Path(__file__).resolve().parent/'r9b_pass.txt'
    if '--replay' in sys.argv:
        saved={int(s.split()[0]):s.split()[:4] for s in path.read_text().splitlines()}
        ks=range(int(sys.argv[1]),int(sys.argv[2])+1)
        with ProcessPoolExecutor(6) as pool:
            for k,line in pool.map(job,ks):
                assert line.split()[:4]==saved[k] and ' PASS ' in line,line
                print(k,'PASS',flush=True)
        sys.exit(0)
    done={int(s.split()[0]) for s in path.read_text().splitlines() if ' PASS ' in s} if path.exists() else set()
    ks=[i for i in range(int(sys.argv[1]),int(sys.argv[2])+1) if i not in done]
    ks.sort(key=lambda i:(not (321<=i<=383 or i in [234,235,400]),i%10!=0,i%5!=0,-i))
    with ProcessPoolExecutor(6) as pool,path.open('a') as f:
        for k,line in pool.map(job,ks):
            print(line,file=f,flush=True)


