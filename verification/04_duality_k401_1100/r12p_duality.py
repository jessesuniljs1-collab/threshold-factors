"""Replay the Round 11A verifier with Round 12P-only outputs."""
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor

HERE = Path(__file__).resolve().parent
from r11a_cert import run

BASE = [-32,-22,-16,-10,-4,-2,4,6,12,14,16]
SEEDS = {
    1001: BASE,
    1020: BASE+[18],
    1035: [-32,-22,-16,-10,-8,-2,4,6,12,14,16,18],
    1060: [-32,-26,-16,-10,-8,-2,4,6,8,14,16,18],
    1070: [-36,-26,-16,-10,-8,-2,0,6,8,14,16,18],
    1075: [-36,-26,-20,-10,-8,-2,0,6,8,14,16,18],
    1080: [-36,-26,-20,-14,-8,-2,0,6,8,14,16,18],
    1100: [-36,-26,-20,-14,-8,-2,0,6,8,14,16,18,20],
}
SEEDS[1090] = SEEDS[1080]


def valid(k, offsets):
    return (offsets == sorted(set(offsets))
            and all(o % 4 == 2*i % 4 and o <= 2*i-4
                    and 2*k+k%2+o > 0 for i, o in enumerate(offsets)))


def block(lo, hi):
    offsets = SEEDS[lo]
    path = HERE / f"r12p_duality_{lo}_{hi}.txt"
    with path.open("w", encoding="utf-8") as out:
        for k in range(lo, hi+1):
            candidates = [SEEDS[k], offsets] if k in SEEDS else [offsets]
            for seed in dict.fromkeys(map(tuple, candidates)):
                assert valid(k, list(seed))
                result, root, status, history = run(k, list(seed))
                print(k, result, root, status, repr(history), file=out, flush=True)
                if status == "PASS":
                    assert valid(k, result)
                    offsets = result
                    break


if __name__ == "__main__":
    blocks = [(1001,1019),(1020,1034),(1035,1059),(1060,1074),(1075,1089),(1090,1100)]
    with ProcessPoolExecutor(max_workers=4) as pool:
        for future in [pool.submit(block, lo, hi) for lo, hi in blocks]:
            future.result()
