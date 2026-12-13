# Claude replay of G12p's counterexample to G12n Lemma 1.3 (|S_n| <= 1 with parity m_j = j + c (mod 2), strictly increasing m_j)
from itertools import product

assert __debug__
t = [195, 410, 615]
sites = range(-2, 12)
# If all partial errors are bounded by 2, the individual errors are
# bounded by 4. The search therefore contains every possible solution.
assert 100*(sites.start-1) < min(t)-400
assert max(t)+400 < 100*sites.stop


def admissible(shift, bound):
    results = []
    for sequence in product(sites, repeat=len(t)):
        if any((site-index-1-shift) % 2 for index, site in enumerate(sequence)):
            continue
        if any(a >= b for a, b in zip(sequence, sequence[1:])):
            continue
        error = 0
        for site, target in zip(sequence, t):
            error += 100*site-target
            if abs(error) > 100*bound:
                break
        else:
            results.append(sequence)
    return results


for c in (0, 1):
    ok = admissible(c, 1)
    assert ok == ([(2, 5, 6)] if c else [])
    print("c_par", c, "admissible strictly increasing sequences:", ok)
for c in (0, 1):
    ok = admissible(c, 2)
    assert len(ok) == 5
    print("S_max=2, c_par", c, "count", len(ok), ok[:3])
