# Claude replay of G12r's correction to the G12d Gauss-Meixner lower bound for B_s (direct moments, no quadrature weights).
# Law p_k ~ q^k T(k), k>=1, T(x) = (x-1)^(beta-1) * prod_{j != i,i+1} (x - x_j)^2, x_j = Meixner zeros (Jacobi matrix, parameter q0).
# Feasibility V<=E at q0; then hold T fixed and raise q until V=E: bound = E there. Maximise over (q0, i).
import numpy as np
from scipy.special import logsumexp
from scipy.optimize import brentq, minimize_scalar
def zeros(m, beta, c):
    n = np.arange(m)
    a = (n + (n + beta) * c) / (1 - c)
    b = np.sqrt(np.arange(1, m) * (np.arange(1, m) + beta - 1) * c) / (1 - c)
    return np.linalg.eigvalsh(np.diag(a) + np.diag(b, 1) + np.diag(b, -1)) + beta
K = np.arange(1, 20001, dtype=float)
def EV(logT, q):
    lp = K * np.log(q) + logT; lp -= logsumexp(lp); p = np.exp(lp)
    E = (p * K).sum(); return E, (p * K * K).sum() - E * E
def bound(s, y0, i):
    if s % 2: m, beta = (s + 3) // 2, 1
    else: m, beta = (s + 2) // 2, 2
    q0 = y0 / (1 + y0); x = zeros(m, beta, q0)
    keep = np.delete(x, [i, i + 1])
    logT = 2 * np.log(np.abs(K[:, None] - keep[None, :])).sum(1)
    if beta == 2:
        with np.errstate(divide='ignore'): logT = logT + np.log(K - 1)
    E0, V0 = EV(logT, q0)
    if not (V0 <= E0): return None
    g = lambda lq: (lambda ev: ev[1] - ev[0])(EV(logT, 1 / (1 + np.exp(-lq))))
    lq0 = np.log(y0); hi = lq0 + 0.02
    while g(hi) < 0: hi += 0.02
    lq1 = brentq(g, lq0, hi, xtol=1e-13); return EV(logT, 1 / (1 + np.exp(-lq1)))[0]
Bexact = {20: 62.27037, 37: 173.53762, 60: 418.44844}
for s in (20, 37, 60):
    best = (-1, None)
    m = (s + 3) // 2 if s % 2 else (s + 2) // 2
    for i in range(m - 1):
        ys = np.linspace(0.2 * s / np.pi**2, 3.0 * s / np.pi**2, 57)
        vals = [(bound(s, y, i) or -1) for y in ys]
        j = int(np.argmax(vals))
        if vals[j] < 0: continue
        lo, hi = ys[max(j - 1, 0)], ys[min(j + 1, len(ys) - 1)]
        r = minimize_scalar(lambda y: -(bound(s, y, i) or -1), bounds=(lo, hi), method='bounded', options={'xatol': 1e-7})
        b = max(vals[j], -r.fun)
        if b > best[0]: best = (b, (round(float(r.x), 5), i))
    print(f"s={s}: best Meixner bound {best[0]:.5f} at (y0,i)={best[1]};  exact B_s={Bexact[s]};  (s^2+8s)/pi^2={(s*s+8*s)/np.pi**2:.5f};  C={best[0]-(s*s+8*s)/np.pi**2:.4f}", flush=True)
