"""Resume saved chunk prefixes and run the separately named near-tie checks."""
from r11a_cert import out, run, seed, block
from concurrent.futures import ProcessPoolExecutor
import sys

NEAR = {
    797: [-24,-18,-8,-6,0,2,8,10],
    838: [-24,-18,-12,-6,0,2,8,10,12],
    839: [-24,-18,-12,-6,0,2,8,10,12],
    921: [-28,-18,-12,-4,2,4,10,12,14],
    932: [-28,-22,-12,-4,2,4,10,12,14],
    949: [-32,-22,-16,-10,-4,-2,4,6,12,14,16],
    960: [-32,-22,-16,-10,-4,-2,4,6,12,14,16],
}

def validate_line(line):
    k, offsets, x, status, _ = line.split(maxsplit=4)
    k, x = int(k), int(x)
    offsets = [int(v) for v in offsets.split(',')]
    assert status == 'PASS' and 10**24 < x < k*10**24
    assert offsets == sorted(set(offsets))
    assert all(o % 4 == 2*i % 4 and o <= 2*i-4
               for i,o in enumerate(offsets))
    assert 2*k+k%2+offsets[0]>0
    return k, offsets

def resume(start):
    end = start+29
    path = out/f'r11a_cert_{start}_{end}.txt'
    rows = path.read_text().splitlines()
    assert len(rows) <= 30
    for expect,line in enumerate(rows,start):
        k, offsets = validate_line(line)
        assert k == expect
    # Use a distinct continuation log to preserve the original byte stream.
    if len(rows)<30:
        block((start+len(rows),end,offsets))

def near():
    with (out/'r11a_cert_near.txt').open('w') as stream:
        for k,o in NEAR.items():
            offsets,x,status,hist=run(k,o)
            print(k,','.join(map(str,offsets)),x,status,repr(hist),file=stream,flush=True)

if __name__ == '__main__':
    with ProcessPoolExecutor(6) as pool:
        futures = [pool.submit(resume,k) for k in range(611,791,30)]
        futures.append(pool.submit(near))
        for future in futures:
            future.result()
