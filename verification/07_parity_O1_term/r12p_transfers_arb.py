"""Outward-rounded certificates for the restricted-family Round 12P transfers."""
from flint import acb, arb, ctx

assert __debug__
ctx.dps = 75


def enclosed(center):
    # Round 10B parameter enclosures, as in r11b_transfer_arb.py.
    return arb(center + " +/- 1e-55")


v = enclosed("0.73122823726003406647310242828485394627550467630371102654")
c = enclosed("0.98239062862609340225465374059900235894669450648999624924")
d = enclosed("1.01618993533187537961111648892393933312511280533109352769")
y = enclosed("0.82694353849456488009601389819042142674197057842117175200")
m = enclosed("0.96673918375825722841856451063408784516722266752693654835")
a = 1 - acb(m*m).elliptic_e().real / acb(m*m).elliptic_k().real
A = d*d*a
pi = arb.pi()
T = ((y*y+c*c)*(y*y+d*d)).sqrt()

# Each panel has half width h=1/16. The inscribed Cauchy disk in
# the complex square has radius R=1/8, so h/R=1/2.
# The n-point Gaussian rule integrates through degree 2n-1 and
# its weights are positive and sum to the panel length.
n = 32
h = arb(1)/16
radius = arb("0 +/- 0.125")
rule = [arb.legendre_p_root(n, j, weight=True) for j in range(n)]
centers = [h*(2*j+1) for j in range(8)]
boxes = [acb(center+radius, radius) for center in centers]
nodes = [(center+h*z, h*w) for center in centers for z, w in rule]


def error_bound(values):
    bounds = [value.abs_upper() for value in values]
    assert all(bound.is_finite() for bound in bounds)
    # Taylor tail <= 2 M * 2^(-2n), counted once in the integral
    # and once in the quadrature sum, over total length one.
    return (max(bounds)*4/arb(2)**(2*n)).upper()


def position(u):
    return (c+d)/2-(d-c)/2*(pi*u).cos()


def density_derivative_weight(t):
    return 4/v*(t*t-A)/((t+c)*(t+d)).sqrt(analytic=True)


def contrast(x, t):
    return (1+t*t/(y*y)).log(analytic=True)/2-(1+t/x).log(analytic=True)


def contrast_derivative(x, t):
    return 1/x-1/(x+t)


t_boxes = [(t, density_derivative_weight(t)) for t in map(position, boxes)]
t_nodes = [(t, weight*density_derivative_weight(t))
           for u, weight in nodes for t in [position(acb(u))]]
x_band = acb(c.union(d))
contrast_error = error_bound(w*contrast(x_band, t) for t, w in t_boxes)
derivative_error = error_bound(w*contrast_derivative(x_band, t) for t, w in t_boxes)


def approximate_integral(x, kernel):
    return sum(w*kernel(x, t) for t, w in t_nodes)


def error_ball(bound):
    return (-bound).union(bound)


def contrast_at(x):
    return approximate_integral(acb(x), contrast).real + error_ball(contrast_error)


def derivative_at(x):
    return (approximate_integral(acb(x), contrast_derivative).real
            + error_ball(derivative_error))


def split(x, i, j, offset):
    gap = j*(y/x).log()+i*contrast_at(x)+2*i*x/v
    return v*v*gap/(2*(x*x+y*y))-offset*v


def split_derivative(x, i, j):
    gap = j*(y/x).log()+i*contrast_at(x)+2*i*x/v
    slope = -j/x+i*derivative_at(x)+2*i/v
    return v*v*(slope - 2*x*gap/(x*x+y*y))/(2*(x*x+y*y))


for label, i, j, offset, lower, upper in [
    ("E2 - 2v", 4, 4, 2, "-0.0056", "0.0055"),
    ("Eeo - v", 3, 2, 1, "0.3935", "0.3977"),
]:
    for panel in range(64):
        x = (c+(d-c)*panel/64).union(c+(d-c)*(panel+1)/64)
        assert split_derivative(x, i, j) < 0, (label, panel)
    low_endpoint = split(d, i, j, offset)
    high_endpoint = split(c, i, j, offset)
    assert arb(lower) < low_endpoint < high_endpoint < arb(upper)
    if offset == 1:
        assert high_endpoint-low_endpoint < arb("0.003857")
    print(label, "endpoint balls", low_endpoint.str(25), high_endpoint.str(25))


def model_integral(i, j, D):
    def integrand(u):
        x = position(u)
        harmonic = 2*T*x/((x*x+y*y)*((x+c)*(x+d)).sqrt(analytic=True))
        exponent = (2*(x*x+y*y)*D/(v*v) - j*(y/x).log(analytic=True)
                    - i*approximate_integral(x, contrast) - 2*i*x/v)
        return harmonic*exponent.exp()

    approximate = sum(weight*integrand(acb(u)) for u, weight in nodes).real
    outer_error = error_bound(integrand(box) for box in boxes)
    # The approximate integrand is positive on the real path. Its pointwise
    # ratio to the exact integrand is enclosed by exp(+/- i*contrast_error).
    return (approximate+error_ball(outer_error))*error_ball(i*contrast_error).exp()


for label, i, j, motion, lower, upper in [
    ("v - D_oe(mu_H)", 1, 2, -1, "0.3956889790", "0.3956889793"),
    ("D_eo(mu_H) - v", 3, 2, 1, "0.3956646751", "0.3956646849"),
]:
    left = model_integral(i, j, v+motion*arb(lower))
    right = model_integral(i, j, v+motion*arb(upper))
    if motion == -1:
        left, right = right, left
    assert left < 1 < right, (label, left, right)
    print(label, "in", lower, upper, "with J-1 signs", (left-1).str(8), (right-1).str(8))

print("T - y^2", (T-y*y).str(25))

