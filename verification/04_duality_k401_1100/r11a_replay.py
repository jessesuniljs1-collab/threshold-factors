"""Replay selected PASS rows without searching for alternative stencils."""
from r11a_check import read_extended_rows, read_integer_rows, read_rows
from r11a_cert import cert
from concurrent.futures import ProcessPoolExecutor
import sys

def replay(case):
    k, offsets, expected, integer = case
    if integer:
        from r10a_cert import verify
        actual = verify(k,offsets)
    else:
        actual, bad = cert(k,offsets)
        assert not bad
    assert actual == expected
    return k, actual

if __name__ == '__main__':
    middle, _ = read_rows()
    rows = read_integer_rows() | middle | read_extended_rows()
    integer = '--integer' in sys.argv
    keys = [int(arg) for arg in sys.argv[1:] if arg != '--integer']
    assert keys
    with ProcessPoolExecutor(min(3,len(keys))) as pool:
        for k,x in pool.map(replay,[(k,*rows[k],integer) for k in keys]):
            print(k,x,'PASS',flush=True)
