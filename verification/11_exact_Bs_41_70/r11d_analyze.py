"""Exact active-set counts and descriptive floating-point fits."""
import json
from fractions import Fraction
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
GEMINI = [
    '209.0891335492932', '218.6532967575892', '227.8470940980170',
    '237.6906263905467', '247.2742139930364', '257.3609078290725',
    '267.1143270560517', '277.5090450342361', '288.0000922932272',
    '299.1573020147379',
]
HALF_CELL = Fraction(1, 2 * 10**30)


def pairs(nodes):
    if len(nodes) % 2:
        assert nodes[0] == 1
        nodes = nodes[1:]
    answer = list(zip(nodes[::2], nodes[1::2]))
    assert all(b == a + 1 for a, b in answer)
    return answer


def count_far(nodes, radius):
    assert all(abs(radius - k) > HALF_CELL for k in nodes)
    return sum(a > radius for a, b in pairs(nodes))


def load():
    values = []
    for s in range(19, 61):
        path = HERE / f"r{10 if s <= 40 else 11}d_{s}.json"
        if not path.exists():
            continue
        obj = json.loads(path.read_text(encoding="ascii"))
        if isinstance(obj, dict):
            continue
        n, nodes, moved, radius, q, g, p, lo, hi, rows = obj
        assert n == s
        r = Fraction(radius)
        far = count_far(nodes, r)
        if moved is not None:
            assert count_far(sorted(set(nodes)-{moved}|{moved+2}), r) == far
        if 41 <= s <= 50:
            assert abs(r - Fraction(GEMINI[s-41])) + HALF_CELL < Fraction(1, 2*10**13)
        values.append((s, r))
        if s >= 41:
            degree = lambda expr, var: max(
                (int(a.split('**')[-1]) for a in expr.split()
                 if var+'**' in a), default=1)
            unit = 10**12
            rounded = (r*unit + Fraction(1, 2)) // 1
            assert (rounded-Fraction(1, 2))/unit < r-HALF_CELL
            assert r+HALF_CELL < (rounded+Fraction(1, 2))/unit
            radius12 = f'{rounded//unit}.{rounded%unit:012d}'
            print(f'|[{s}](../scratch/{path.name})|{radius12}|'
                  f'{moved or "pure"}|{far}|{degree(g,"y")}|'
                  f'{degree(p,"r")}|{rows}|')
    return values


def fit(values, start):
    data = np.array([(s, float(r)) for s, r in values if s >= start])
    s, r = data.T
    residual = r-s*s/np.pi**2
    expected = 8/np.pi**2
    remainder = residual-expected*s
    print(f's={start}..{int(max(s))}, n={len(s)}')
    print(f'fixed a={expected:.8f}: b={remainder.mean():.6f}, '
          f'range=[{min(remainder):.6f},{max(remainder):.6f}], '
          f'RMS={np.std(remainder):.6f}')
    linear = np.array([s, np.ones_like(s)]).T
    a, b = np.linalg.lstsq(linear, residual, rcond=None)[0]
    print(f'linear: a={a:.8f}, b={b:.6f}, '
          f'RMS={np.std(residual-a*s-b):.6f}')
    best = None
    for period in np.linspace(9, 13, 801):
        theta = 2 * np.pi * s / period
        design = np.column_stack([linear, np.cos(theta), np.sin(theta), (-1)**s])
        coefficients = np.linalg.lstsq(design, residual, rcond=None)[0]
        error = np.sqrt(np.mean((residual-design@coefficients)**2))
        if best is None or error < best[0]:
            best = error, period, coefficients
    error, period, (a, b, u, v, parity) = best
    print(f'periodic: a={a:.8f}, b={b:.6f}, period={period:.3f}, '
          f'amplitude={np.hypot(u,v):.6f}, parity={parity:.6f}, RMS={error:.6f}')


if __name__ == '__main__':
    assert __debug__
    dataset = load()
    for start in (19, 27, 38, 41, 49):
        if sum(s >= start for s, _ in dataset) >= 6:
            fit(dataset, start)

