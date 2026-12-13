"""Rational alternative if minimal-polynomial elimination or isolation fails."""
import argparse
import json
import sys
from pathlib import Path

from x1verify import F, geom, monic, dot, certify_upper
from x1upper import cover
from r11d_run import propose

HERE = Path(__file__).resolve().parent


def normalized_moments(s, y, nodes):
    assert len(nodes) == s - 1 and sorted(set(nodes)) == list(nodes)
    assert all(type(j) is int and j > 0 for j in nodes)
    # Lattice positivity follows by scanning through the largest root.
    poly = monic(nodes)
    for k in range(1, nodes[-1] + 1):
        value = 0
        for coefficient in reversed(poly):
            value = value * k + coefficient
        assert value >= 0
    m = geom(y, s + 1)
    z, a, b = [dot(poly, m[j:]) for j in range(3)]
    assert z > 0
    return F(a, z), F(b, z)


def lower_from_witness(s, y, nodes, other, weight):
    assert y > 0 and 0 <= weight <= 1
    a, b = normalized_moments(s, y, nodes)
    c, d = normalized_moments(s, y, other)
    mean, second = (1 - weight) * a + weight * c, (1 - weight) * b + weight * d
    lower = (second - mean) / mean
    assert 0 < lower <= mean
    return lower


def search(s):
    y_str, nodes, other = propose(s)
    y = F(y_str)
    # The unshifted variance test is concave in the convex weight since the
    # mean is affine. Approach its maximal feasible mean by bisection.
    for offset in [0] + [-F(k, 10**8) for k in (1, 2, 4, 10, 100, 1000)]:
        p = y + offset
        a, b = normalized_moments(s, p, nodes)
        c, d = normalized_moments(s, p, other)
        if a > c:
            nodes, other = other, nodes
            a, b, c, d = c, d, a, b
        if b > a * a + a:
            continue
        def feasible(w):
            mean = a + w * (c - a)
            return b + w * (d - b) <= mean * mean + mean
        lo, hi = F(0), F(1)
        if feasible(hi):
            lo = hi
        else:
            for _ in range(40):
                mid = (lo + hi) / 2
                if feasible(mid):
                    lo = mid
                else:
                    hi = mid
        return p, nodes, other, lo
    raise ValueError(f"no feasible lower witness for {s}")


def audit(obj):
    s, y, nodes, other, weight, lower, upper, rows = obj
    assert lower_from_witness(s, F(y), nodes, other, F(weight)) == F(lower)
    assert F(lower) < F(upper)
    certify_upper(s, F(upper), rows)


def enclose(s):
    y, nodes, other, weight = search(s)
    lower = lower_from_witness(s, y, nodes, other, weight)
    for gap in [F(1, 1000), F(1, 100), F(1, 20), F(1, 5), F(1), F(4)]:
        upper = F((lower * 10**6) // 1 + 1, 10**6) + gap
        result = cover(s, upper)
        print(s, "target", float(upper), "passed", result[0], flush=True)
        if result[0]:
            obj = [s, str(y), nodes, other, str(weight),
                   str(lower), str(upper), result[1]]
            audit(obj)
            (HERE / f"r11d_{s}.json").write_text(
                json.dumps({"enclosure": obj}), encoding="ascii"
            )
            return
    raise ValueError(f"no upper cover for {s}")


if __name__ == "__main__":
    assert __debug__
    parser = argparse.ArgumentParser()
    parser.add_argument("s", type=int, nargs="+")
    parser.add_argument("--audit", action="store_true")
    args = parser.parse_args()
    for degree in args.s:
        if args.audit:
            audit(json.loads((HERE / f"r11d_{degree}.json").read_text())["enclosure"])
        elif not (HERE / f"r11d_{degree}.json").exists():
            enclose(degree)
