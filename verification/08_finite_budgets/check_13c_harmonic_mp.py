# Claude: N = 21 harmonic optimum at 50 digits (float64 GEVP is ill-conditioned at L = 10).
import mpmath as mp
mp.mp.dps = 50
L = 10
def Mr(r, w):
    return mp.matrix([[mp.factorial(r) / (1 - 1j*w*(j-l))**(r+1) for l in range(L+1)] for j in range(L+1)])
def lam(alpha, w, M0, M1, M2):
    C = mp.cholesky(M1); Ci = C**-1
    A = Ci * (alpha*M0 + M2/alpha) * Ci.transpose_conj()
    E = mp.eigh(A, eigvals_only=True)
    return min(mp.re(e) for e in E)
def scv(w):
    M0, M1, M2 = Mr(0, w), Mr(1, w), Mr(2, w)
    f = lambda la: lam(mp.e**la, w, M0, M1, M2)
    a, b = mp.mpf(-2), mp.mpf(6)
    g = (mp.sqrt(5)-1)/2
    for _ in range(70):
        c, d = b - g*(b-a), a + g*(b-a)
        if f(c) < f(d): b = d
        else: a = c
    return (f((a+b)/2)/2)**2 - 1
for w in ('0.6900', '0.691278484', '0.6925'):
    print(w, mp.nstr(441*scv(mp.mpf(w)), 15), flush=True)
