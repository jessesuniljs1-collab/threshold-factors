"""Numerical fits and Poisson prefactors from existing exact certificates."""
import argparse
import sys
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import ellipk, ellipe, ellipkinc, ellipeinc, logsumexp

VERIFICATION = Path(__file__).resolve().parents[1]
GROWTH = next(VERIFICATION.glob('06_*'))
DUALITY = next(VERIFICATION.glob('04_*'))
V0 = 0.731228237260034066473102428284853946
ELL = 0.079455897272797129971070678531405643
C = 0.982390628626093402254653740599002359
D = 1.016189935331875379611116488923939333
Y = 0.826943538494564880096013898190421427
DELTA = V0 / 2 - 2 * ELL * np.log(Y)


def load_certificates():
    sys.path.insert(0, str(GROWTH))
    from r9b_cert import run
    data = {1: (1., ())}
    for k in range(2, 118):
        low, _, high = run(k, [], False)
        assert low == high
        data[k] = (low / 10**24, ())
    for directory, name in [
        (GROWTH, "r9b_pass.txt"),
        (DUALITY, "r10a_cert_401_402.txt"),
        (DUALITY, "r10a_cert_403_610.txt"),
    ]:
        for line in (directory / name).read_text().splitlines():
            k, holes, value, status, *_ = line.split()
            k = int(k)
            assert status == "PASS" and k not in data
            data[k] = (int(value) / 10**24, tuple(map(int, holes.split(","))))
    assert sorted(data) == list(range(1, 611))
    return data


def fit(data):
    print("cutoff parity count intercept log(k)/k 1/k rmse max_abs design_condition")
    for lo in [118, 236, 320, 400, 500, 550]:
        for parity in (0, 1):
            ks = np.arange(lo + (parity - lo) % 2, 611, 2)
            log = np.log(ks)
            target = np.array([data[k][0] for k in ks]) - V0 * ks + ELL * log
            design = np.array([np.ones_like(log), log / ks, 1 / ks]).T
            coef = np.linalg.lstsq(design, target, rcond=None)[0]
            err = target - design @ coef
            print(lo, parity, len(ks), *np.round(coef, 7),
                  f"{np.sqrt(np.mean(err**2)):.6f}", f"{max(abs(err)):.6f}",
                  f"{np.linalg.cond(design):.0f}")
    r = {k: value - V0 * k + ELL * np.log(k) for k, (value, _) in data.items()}
    for lo in [119, 301, 401, 501, 551]:
        ks = range(lo, 610, 2)
        split = np.array([r[k] - (r[k-1] + r[k+1])/2 for k in ks])
        stable = np.array([x for x, k in zip(split, ks)
                           if data[k-1][1] == data[k][1] == data[k+1][1]])
        print("split", lo, len(split), split.min(), split.max(), split.mean(),
              split.std(), "fixed stencil", len(stable), stable.mean(),
              "offset from prediction", split.mean() - DELTA)
    print("predicted split", DELTA)


def equilibrium(v):
    def params(m):
        q = m*m
        n = 1-q
        k = ellipk(q)
        e = ellipe(q)
        j = 2*e/k-n
        d = 2/k/j
        return 4/k**2/j, m*d, d, n, 1-e/k
    m = brentq(lambda m: params(m)[0]-v, .90, .999)
    _, c, d, n, a = params(m)

    def rho(t):
        if t <= c:
            return 1.
        if t >= d:
            return 0.
        psi = np.arcsin(np.sqrt((1-t**2/d**2)/n))
        return 4*d/(np.pi*v)*(ellipeinc(psi,n)-a*ellipkinc(psi,n))

    def integral(f):
        return quad(f, 0, c, epsabs=1e-12)[0] + quad(
            lambda t: rho(t)*f(t), c, d, epsabs=1e-12)[0]

    y = brentq(lambda y: integral(lambda t: 2*y/(y*y+t*t)) + 4*y/v - 2*np.pi, .65, 1)
    bc = (4/v)*(y*y+d*d*a)/np.sqrt((y*y+c*c)*(y*y+d*d))
    lam = integral(lambda t: np.log(abs(d*d-t*t))) - 2*d*d/v
    return c, d, y, bc, lam, integral


def positive_sites(k, offsets):
    parity = k % 2
    holes = {2*k + parity + h for h in offsets}
    edge = 2*k-2+parity+2*len(holes)
    sites = np.array([j for j in range(2-parity, edge+1, 2) if j not in holes])
    assert len(sites) == k-1+parity
    return sites


def prefactors(data):
    print("k saddle imag_excess real_excess r fitted_from_prefactors")
    for k in [118, 119, 234, 235, 300, 301, 380, 381, 400, 401, 498, 499,
              500, 501, 548, 549, 576, 577, 609, 610]:
        var, offsets = data[k]
        v = var / k
        _, _, y, bc, lam, integral = equilibrium(v)
        roots = positive_sites(k, offsets) / (2*k)
        extra = 1-k%2
        di = np.log(y*y+roots**2).sum()+2*extra*np.log(y) - k*integral(
            lambda t: np.log(y*y+t*t))
        mask = np.arange(2-k%2, 8*k+1, 2)
        x = mask[~np.isin(mask, np.rint(2*k*roots).astype(int))]/(2*k)
        logs = np.log(np.abs(x[:,None]**2-roots[None,:]**2)).sum(axis=1)
        logs += 2*extra*np.log(x)-2*k*x*x/v
        dr = np.log(2/k) + logsumexp(logs) - k*lam
        r = var-V0*k+ELL*np.log(k)
        a = np.log(2*np.sqrt(2*np.pi/bc))
        print(k, *np.round([a, di, dr, r, 2*ELL*(a+di-dr)], 8))


def transfer():
    c, d, y, _, _, integral = equilibrium(V0)
    im = 2*np.log(y) + integral(lambda t: t/(y*y+t*t))
    def variance_increment(x):
        re = 2*np.log(x) + integral(lambda t: 1/(x+t)) - 2*x/V0
        return (im-re)*V0**2/(2*(x*x+y*y))
    xs = np.linspace(c, d, 101)
    differences = V0 - np.array([variance_increment(x) for x in xs])
    print("same-stencil parity transfer split at c,1,d",
          *[V0-variance_increment(x) for x in (c,1,d)])
    print("same-stencil transfer sampled range", differences.min(), differences.max())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--transfer-only", action="store_true")
    args = parser.parse_args()
    transfer()
    if not args.transfer_only:
        data = load_certificates()
        fit(data)
        prefactors(data)
