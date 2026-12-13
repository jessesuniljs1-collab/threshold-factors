"""Audit the JSON with 10D's parser and sign tests, then replay the local proof."""
import argparse
import json
import sys
from pathlib import Path

sys.set_int_max_str_digits(100000)
sys.path.insert(0, str(next(Path(__file__).resolve().parents[1].glob('10_*'))))
from r10d_audit import decode, fast_factors, fp, pos, cross, Q, R, Y, S

HERE = Path(__file__).resolve().parent


def audit(s, local):
    row = json.loads((HERE / f"r11d_{s}.json").read_text(encoding="ascii"))
    n, nodes, moved, radius, q, py, pr, left, right, count = row
    assert n == s and len(nodes) == s - 1 and nodes == sorted(set(nodes))
    assert all(type(i) is int and i > 0 for i in nodes)
    assert moved is None or (moved in nodes and moved + 2 not in nodes)
    assert type(count) is int and count > 0
    half = Q(1, 2 * 10**30)
    polys = []
    for expr, var, decimal in [(py, Y, q), (pr, R, radius)]:
        p = decode(expr, var)
        assert fast_factors(fp(p)) == [
            S.Poly.from_list(p.all_coeffs(), R, domain=S.ZZ)
        ]
        lo, hi = Q(decimal) - half, Q(decimal) + half
        if var == Y:
            assert 0 < lo < hi < 1
            lo, hi = lo / (1 - lo), hi / (1 - hi)
            assert Q(left) < lo < hi < Q(right)
        assert cross(p, lo, hi)
        assert pos(p.diff(), lo, hi) or pos(-p.diff(), lo, hi)
        polys.append(p)
    if local:
        import r11d_exact as ex

        replay = ex.solve(s)
        # A different discovery seed can change the chosen central interval.
        assert json.loads(json.dumps(replay[:7])) == row[:7]
        ex.moments.cache_clear()
    print(f"audit {s}: y degree {polys[0].degree()}, r degree {polys[1].degree()}"
          f", {count} exterior rows, local replay {local}", flush=True)


if __name__ == "__main__":
    assert __debug__
    parser = argparse.ArgumentParser()
    parser.add_argument("s", nargs="+", type=int)
    parser.add_argument("--local", action="store_true")
    args = parser.parse_args()
    for degree in args.s:
        audit(degree, args.local)
