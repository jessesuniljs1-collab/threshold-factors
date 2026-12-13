# Claude replay of G13b numerics: (1) edge constants C_c, C_d; (2) hole / outermost-zero margins vs c(v_k), d(v_k) on k = 611..1000
# (CSV = Codex 11A certificates). Uses the audited Codex equilibrium solver r11b_fit.equilibrium and positive_sites.
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0, str(next(Path(__file__).resolve().parents[1].glob("04_*"))))
from r11a_check import read_rows
from r11b_fit import equilibrium, positive_sites, V0, C, D
A0 = 0.633252547311
Cc = 8/(np.pi*V0)*(C*C-A0)/np.sqrt(2*C*(D*D-C*C)); Cd = 8/(np.pi*V0)*(D*D-A0)/np.sqrt(2*D*(D*D-C*C))
print(f"C_c = {Cc:.8f} (G13b 3.17206805)   C_d = {Cd:.8f} (G13b 3.75376056)   (2/3)C_c = {2*Cc/3:.4f}")
rows = []
for k, (offs, root) in sorted(read_rows()[0].items()):
    g = root / 1e24
    c, d, *_ = equilibrium(g / k)
    holes = [2*k + k % 2 + h for h in offs]; sites = positive_sites(k, offs)
    rows.append((k, len(offs), (min(holes)/(2*k) - c)*k, (max(sites)/(2*k) - d)*k))
a = np.array(rows)
print(f"k = {int(a[0,0])}..{int(a[-1,0])} ({len(a)} stencils)")
print(f"(min hole - c(v_k))*k : min {a[:,2].min():.3f}  max {a[:,2].max():.3f}  mean {a[:,2].mean():.3f}   (G13b: [0.661, 3.239], mean 1.884)")
print(f"(t_max - d(v_k))*k    : min {a[:,3].min():.3f}  max {a[:,3].max():.3f}  mean {a[:,3].mean():.3f}   (G13b: [-6.332, -4.041], mean -5.188)")
print("holes below c(v_k):", int((a[:,2] < 0).sum()), "  zeros beyond d(v_k):", int((a[:,3] > 0).sum()))
