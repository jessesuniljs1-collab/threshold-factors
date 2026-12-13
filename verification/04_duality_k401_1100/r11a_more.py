"""Run the remaining blocks and retry three failed candidates from preserved logs."""
from r11a_cert import out, run, block
from concurrent.futures import ProcessPoolExecutor

TASKS = [
    (791,820,[-24,-18,-8,-6,0,2,8,10]),
    (821,860,[-24,-18,-12,-6,0,2,8,10,12]),
    (861,900,[-28,-18,-12,-6,0,2,8,10,12]),
    (901,940,[-28,-18,-12,-6,-4,2,4,10,12,14]),
    (941,970,[-28,-22,-16,-10,-4,2,4,10,12,14]),
    (971,1000,[-32,-22,-16,-10,-4,-2,4,6,12,14,16]),
]
RETRIES = {
    650: [-20,-14,-4,-2,4,6],
    921: [-28,-18,-12,-6,-4,2,4,10,12,14],
    932: [-28,-22,-12,-6,-4,2,4,10,12,14],
}
def retries():
    with (out/'r11a_cert_retry.txt').open('w') as f:
        for k,o in RETRIES.items():
            o,x,status,hist=run(k,o)
            print(k,','.join(map(str,o)),x,status,repr(hist),file=f,flush=True)
if __name__=='__main__':
    with ProcessPoolExecutor(6) as pool:
        jobs=[pool.submit(retries)]
        jobs.extend(pool.submit(block,t) for t in TASKS)
        for job in jobs:
            job.result()
