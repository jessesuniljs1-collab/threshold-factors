# Claude replay: centred parity difference delta_m = r_{2m+1} - (r_{2m} + r_{2m+2})/2 on k = 611..1000 (CSV r_k), block means, 1/k fits.
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0, str(next(Path(__file__).resolve().parents[1].glob("04_*"))))
from r11a_check import read_rows
from r11b_fit import V0, ELL
C = 0.39567055743508544425128506
r = {k: root / 1e24 - k*V0 + ELL*np.log(k)
     for k, (_, root) in read_rows()[0].items()}
ks = [k for k in sorted(r) if k % 2 == 1 and k - 1 in r and k + 1 in r]
d = np.array([r[k] - (r[k-1] + r[k+1]) / 2 for k in ks]); K = np.array(ks, float)
for lo, hi in [(611, 700), (701, 800), (801, 900), (901, 1000)]:
    m = (K >= lo) & (K <= hi); print(f"[{lo},{hi}] n={m.sum()} mean(delta - C) = {np.mean(d[m]) - C:+.3e}  std {np.std(d[m]):.2e}")
A = np.vstack([np.ones_like(K), 1 / K]).T; a, b = np.linalg.lstsq(A, d, rcond=None)[0]
print(f"fit a + b/k on 611..999: a - C = {a - C:+.3e}, b = {b:+.4f}")
A = np.vstack([np.ones_like(K), np.log(K) / K]).T; a2, b2 = np.linalg.lstsq(A, d, rcond=None)[0]
print(f"fit a + b log k/k:       a - C = {a2 - C:+.3e}")
print(f"box value 0.39581036 - C = {0.39581036 - C:+.3e}")
