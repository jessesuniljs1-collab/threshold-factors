"""Search harmonic envelopes and verify every recovered witness separately."""
import argparse
from math import factorial
from flint import acb, arb, ctx




def certified(n, damping, omega, coeff):
    """All input coordinates are explicit integers divided by common scales."""
    assert n == 2*len(coeff)-1 and damping > 0 and omega > 0
    assert __debug__
    m = [arb(0) for _ in range(3)]
    assert all(type(x) is int and type(y) is int for x, y in coeff)
    c = [acb(x, y) for x, y in coeff]
    for k in range(len(c)):
        corr = sum(a*b.conjugate() for a, b in zip(c[k:], c))
        pole = 10**9/acb(damping, -omega*k)
        for d in range(3):
            corr *= pole
            m[d] += (1 if k == 0 else 2)*corr.real*factorial(d)
    assert min(m) > 0
    v = m[2]*m[0]/m[1]**2-1
    assert v > 0
    return n*n*v

def search(n, seeds, maxiter):
    import numpy as np
    from scipy.linalg import eigh
    from scipy.optimize import minimize
    length = (n+1)//2
    i = np.arange(length)
    lags = i[:, None]-i

    def objective(coords, vector=False):
        damp, freq = coords
        if damp <= 0 or freq <= 0:
            return 10.
        pole = 1/(damp+1j*freq*lags)
        try:
            lam, vec = eigh(pole*(1-2*pole+2*pole**2), pole,
                            subset_by_index=(0, 0), check_finite=False)
        except np.linalg.LinAlgError:
            return 10.
        if vector:
            return vec[:, 0]
        return float(lam[0])

    for seed in seeds:
        result = minimize(objective, seed, method="Nelder-Mead",
                          options={"maxiter": maxiter, "xatol": 1e-6})
        damp, freq = (round(a*10**9) for a in result.x)
        vector = objective(np.array([damp, freq])/10**9, vector=True)
        coeff = np.rint(vector.real*10**11)+1j*np.rint(vector.imag*10**11)
        value = certified(n, damp, freq, [(int(z.real), int(z.imag)) for z in coeff])
        print(n, seed, result.success, damp, freq, value.str(20), flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int)
    parser.add_argument("--maxiter", default=120, type=int)
    args = parser.parse_args()
    ctx.dps = 65
    search(args.order, [(12, 5.4), (16, 5.7), (20, 6.0)], args.maxiter)

