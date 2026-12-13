"""Find and certify a fixed tridiagonal SOS gauge for the k=240 stencil."""
from flint import arb, arb_poly, ctx
import mpmath as mp

assert __debug__
K = 240
N = 2*K-1
HOLES = {472, 478}
SITES = [x for x in range(2, 483, 2) if x not in HOLES]


def jacobi():
    ctx.dps = 2000
    p = arb_poly.from_roots([x*x for x in SITES])
    moments = [arb(1)]
    for i in range(K):
        moments.append(moments[-1]*(2*i+1))
    g = arb_poly([u*v for u, v in zip(p.coeffs(), moments[1:])])
    dg = g.derivative()
    V = arb("175.1664764807894715672958395")
    for _ in range(16):
        V = (V-g(V)/dg(V)).mid()
    delta = arb(2)**-3950
    lo, hi = V-delta, V+delta
    assert g(lo) < 0 < g(hi), (V.str(35), g(lo).str(5), g(hi).str(5))
    V = lo.union(hi)
    w = [arb(1)]
    for i in range(K):
        w.append(w[-1]*(2*i+1)*V)
    numerators = (p*arb_poly(w[1:K][::-1])).right_shift(K-1)
    squares = [x*x for x in SITES]
    numerators = numerators.evaluate(squares, algorithm="iter")
    denominators = p.derivative().evaluate(squares, algorithm="iter")
    positive = [b/(2*x*pprime) for b, x, pprime in zip(numerators, squares, denominators)]
    origin = sum(a*moment for a, moment in zip(p.coeffs(), w))/p[0]
    weights = positive[::-1]+[origin]+positive
    assert all(weight > 0 for weight in weights)
    assert sum(weights).contains(1)
    nodes = [-x for x in SITES[::-1]]+[0]+SITES
    current = [weight.sqrt() for weight in weights]
    previous = [arb(0)]*N
    off = arb(0)
    eta = [arb(0)]
    for index in range(1, N):
        residual = [x*u-off*v for x, u, v in zip(nodes, current, previous)]
        eta.append(sum(r**2 for r in residual))
        off = eta[-1].sqrt()
        assert off > 0, index
        previous, current = current, [r/off for r in residual]
    assert all(eta[i].overlaps(i*V) for i in range(1, K+1))
    return [e/V for e in eta]+[arb(0)]


def gauge(eta, factor, rate, floor, end, margin):
    theta = [mp.mpf(1)]*(K+2)
    pivots = [0.0]*(N+1)
    pivots[K+1] = 1+eta[K]-eta[K+1]
    assert pivots[K+1] > 0
    for j in range(K+2, N+1):
        penalty = 0.0
        if j >= K+3:
            penalty = (0.25*eta[j-2]*eta[j-1]*(theta[j-1]-theta[j-2])**2
                       /pivots[j-2])
        before = theta[-1]
        if j == N:
            current = 0.0
        elif j < end:
            limit = factor*pivots[j-1]/mp.sqrt(eta[j-1]*eta[j])
            current = before-min(limit, rate*(before-floor))
        elif (N-j) % 2:
            current = min(before, (1+eta[j-1]*before-penalty-margin)/eta[j])
        else:
            current = before
        pivot = 1+eta[j-1]*before-eta[j]*current-penalty
        if pivot <= 0 or current < 0:
            return j, None
        theta.append(current)
        pivots[j] = pivot
    return N+1, theta


def certify(eta, theta):
    # Convert the proposal to exact dyadic gauge entries before evaluating.
    exact = [arb(int(mp.nint(t*2**650)))/2**650 for t in theta]
    assert exact[K] == exact[K+1] == 1 and exact[N] == 0
    pivots = [arb(0)]*(N+1)
    minimum = [arb(1), arb(1)]
    for j in range(K+1, N+1):
        pivots[j] = 1+eta[j-1]*exact[j-1]-eta[j]*exact[j]
        if j >= K+3:
            pivots[j] -= (eta[j-2]*eta[j-1]*(exact[j-1]-exact[j-2])**2
                          /(4*pivots[j-2]))
        assert pivots[j] > 0, (j, pivots[j])
        parity = (N-j) % 2
        minimum[parity] = min(minimum[parity], pivots[j].lower())
    assert minimum[0] > arb("5.50e-66") and minimum[1] > arb("1.06e-63")
    print("All LDL pivots certified positive. Lower endpoints for S and L, in units of V:",
          *(x.str(12) for x in minimum))


if __name__ == "__main__":
    eta = jacobi()
    print("Jacobi parameter balls and weights certified.", flush=True)
    mp.mp.dps = 225
    center = [mp.mpf(e.mid().str(225, radius=False)) for e in eta]
    best = (0, None)
    for end in range(350, 371):
        for factor in (1.5, 1.55, 1.6, 1.65, 1.7, 1.75, 1.8, 1.85):
            for rate in (0.02, 0.03, 0.05, 0.08, 0.1, 0.15, 0.2):
                for floor in (0.08, 0.10, 0.15, 0.20, 0.25):
                    trial = factor, rate, floor, end, 1e-4
                    stop, theta = gauge(center, *trial)
                    if stop > best[0]:
                        best = stop, trial
                    if theta is not None:
                        print("Gauge parameters", trial)
                        certify(eta, theta)
                        raise SystemExit
    raise AssertionError(("No gauge completed", best))



