"""Try the two pure endpoints when a proposed stationary mixed face fails."""
import argparse
import sys
from concurrent.futures import ProcessPoolExecutor

sys.set_int_max_str_digits(100000)
import r11d_exact as ex
from r11d_run import propose


def save(s, answer):
    path = ex.Path(__file__).with_name(f"r11d_{s}.json")
    path.write_text(ex.json.dumps(answer), encoding="ascii")
    print("done", s, answer[3], answer[-1], flush=True)


def retry(s):
    if ex.Path(__file__).with_name(f"r11d_{s}.json").exists():
        return
    center, i, k = propose(s)
    center = ex.Q(center)
    for nodes in dict.fromkeys((tuple(i), tuple(k))):
        z, m, a = ex.moments(nodes)
        f = a*z - m*z - m*m
        for width in (ex.Q(1, 10000), ex.Q(1, 1000), ex.Q(1, 100)):
            if not ex.cross(f, center-width, center+width):
                continue
            cells = f.intervals(inf=center-width, sup=center+width,
                                eps=ex.Q(1, 10**10))
            for (lo, hi), _ in cells:
                ex.data[s] = nodes, 1, 1
                ex.candidates[s] = (lo+hi)/2, nodes, nodes
                try:
                    save(s, ex.solve(s))
                    return
                except (AssertionError, ValueError) as error:
                    print("pure failure", s, nodes, float((lo+hi)/2),
                          repr(error), flush=True)
            break
    return s


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("s", nargs="+", type=int)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    assert __debug__ and 1 <= args.workers <= 6
    with ProcessPoolExecutor(args.workers) as pool:
        print("failed", list(filter(None, pool.map(retry, args.s))))
