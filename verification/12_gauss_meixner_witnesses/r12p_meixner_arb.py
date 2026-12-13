"""Arb certificates for fixed, corrected Gauss–Meixner lower-bound witnesses."""
from fractions import Fraction
from math import prod

from flint import arb, arb_poly, ctx
from scipy.linalg import eigvalsh_tridiagonal

assert __debug__
ctx.dps = 230


def ball(q):
    return arb(q.numerator)/q.denominator


def meixner_roots(m, beta, y0):
    y = ball(y0)
    diagonal = [beta+j+(2*j+beta)*y for j in range(m)]
    off_sq = [j*(j+beta-1)*y*(1+y) for j in range(1, m)]
    # Numerical Jacobi eigenvalues propose disjoint brackets only.
    approx = eigvalsh_tridiagonal([float(a) for a in diagonal],
                                 [float(a.sqrt()) for a in off_sq])

    def det(x):
        p, q = arb(1), x-diagonal[0]
        for a, b2 in zip(diagonal[1:], off_sq):
            p, q = q, (x-a)*q-b2*p
        return q

    roots = []
    for index, guess in enumerate(approx):
        midpoint = Fraction(round(guess*10**9), 10**9)
        left, right = midpoint-Fraction(1,10**8), midpoint+Fraction(1,10**8)
        assert not roots or roots[-1] < ball(left)
        sign = (-1)**(m-index)
        assert det(ball(left))*sign > 0 > det(ball(right))*sign
        for _ in range(355):
            center = (left+right)/2
            value = det(ball(center))*sign
            assert not value.contains(0)
            if value > 0:
                left = center
            else:
                right = center
        roots.append(ball(left).union(ball(right)))
    # There are exactly m roots, one in each of the m disjoint brackets.
    return roots


def geometric_moment_polynomials(beta, kept):
    degree = 2*len(kept)+beta-1
    # T(k) = (k-1)^(beta-1) prod (k-x_j)^2.  Evaluate T at k >= 1,
    # then recover the Newton coefficients in the (k-1)-basis.
    samples = [(k-1)**(beta-1)*prod((k-x)**2 for x in kept)
               for k in range(1, degree+1+3)]
    result = []
    for order in range(3):
        values = [k**order*T for k, T in enumerate(samples, 1)]
        coefficients = []
        for j in range(degree+order+1):
            coefficients.append(values[0])
            values = [b-a for a, b in zip(values, values[1:])]
        result.append(arb_poly(coefficients))
    return result


def certify(s, y0_text, i, target):
    y0 = Fraction(y0_text)
    beta = 1 if s % 2 else 2
    m = (s+4-beta)//2
    roots = meixner_roots(m, beta, y0)
    assert 0 <= i < m-1
    z, first, second = geometric_moment_polynomials(beta, roots[:i]+roots[i+2:])

    def imbalance(y):
        mass, mean_num = z(y), first(y)
        return (second(y)-mean_num)*mass-mean_num**2

    # Bracket the equality witness with T fixed using the true moments.
    # The rounded seed locates the Meixner zeros.
    left = ball(y0)-arb("0.001")
    assert imbalance(left) < 0, ("seed infeasible", s, y0_text)
    right = ball(y0)+arb("0.001")
    assert imbalance(right) > 0
    for _ in range(210):
        midpoint = (left+right)/2
        value = imbalance(midpoint)
        if value.contains(0):
            break
        if value < 0:
            left = midpoint
        else:
            right = midpoint
    root = left.union(right)
    assert z(root) > 0
    lower_bound = first(root)/z(root)
    C = lower_bound-(s*s+8*s)/arb.pi()**2
    assert arb(target)-arb("0.000005") < lower_bound < arb(target)+arb("0.000005"), lower_bound
    print(s, y0_text, i, "radius ball", lower_bound.str(16), "C ball", C.str(16),
          "at pole", (root/(1+root)).str(16), flush=True)


if __name__ == "__main__":
    for witness in [(20, "2.06848", 8, "60.53869"),
                    (37, "3.38349", 16, "170.73382"),
                    (60, "6.29201", 24, "416.50750")]:
        certify(*witness)




