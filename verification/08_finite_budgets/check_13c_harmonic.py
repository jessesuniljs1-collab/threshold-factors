# Claude replay of G13c harmonic baselines: min SCV over densities |sum_{j<=L} a_j e^{i j w t}|^2 e^{-t} (N = 2L+1),
# via GEVP: min_a m0 m2 / m1^2 = (min_alpha lambda_min(alpha M0 + M2/alpha, M1) / 2)^2, M_r[j,l] = r!/(1 - i w (j-l))^{r+1}.
import numpy as np
from math import factorial
from scipy.linalg import eigh
from scipy.optimize import minimize_scalar
def M(r, L, w):
    j = np.arange(L + 1); D = j[:, None] - j[None, :]
    return factorial(r) / (1 - 1j * w * D) ** (r + 1)
def lam(alpha, L, w):
    A = alpha * M(0, L, w) + M(2, L, w) / alpha
    return eigh(A, M(1, L, w), eigvals_only=True)[0].real
def scv(L, w):
    r = minimize_scalar(lambda la: lam(np.exp(la), L, w), bounds=(-3, 6), method='bounded', options={'xatol': 1e-12})
    return (r.fun / 2) ** 2 - 1
G13c = {3: 1.808114071505, 5: 2.031607507209, 7: 2.101120174873, 9: 2.118707660003, 11: 2.116773858383, 21: 2.059829231750}
for N in (3, 5, 7, 9, 11, 21):
    L = (N - 1) // 2
    ws = np.linspace(0.3, 1.5, 121); vals = [scv(L, w) for w in ws]; i = int(np.argmin(vals))
    r = minimize_scalar(lambda w: scv(L, w), bounds=(ws[max(i-1,0)], ws[min(i+1,120)]), method='bounded', options={'xatol': 1e-10})
    print(f"N={N:2d}: w*={r.x:.9f}  N^2 SCV = {N*N*r.fun:.12f}   (G13c {G13c[N]})", flush=True)
