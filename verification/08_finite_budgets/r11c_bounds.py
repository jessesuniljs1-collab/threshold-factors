"""Outward-rounded two-sided bounds from 10C and a tunable harmonic witness."""
from fractions import Fraction
from flint import arb, ctx
from r10c_table import table
from r8c_check import check as check_sign_tree
from r11c_harmonic import certified
from r11c_coefficients import WITNESSES
from r11c_window import window_moments

# Each row specifies (window length, window power, boundary gap, period tilt).
# Multiple proposals are certified independently. Wider windows cost degree.
CONSTRUCTIONS = {
    1000: [(11, 13, "0.06887004", "15.15668")],
    10000: [(36, 17, "0.02376380", "21.96883")],
    1000000: [(222, 27, "0.00384276", "34.54980")],
}

def ceil_root_scaled(value, scale=10**9):
    target = value*scale**3
    lo, hi = 0, scale
    while hi**3 < target:
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**3 >= target:
            hi = mid
        else:
            lo = mid
    return Fraction(hi, scale)

def obstruction(n):
    d = Fraction(2*n+1)
    for _ in range(50):
        j, threshold = 0, Fraction(144)
        while threshold < d:
            j += 1
            threshold *= Fraction(3, 2)
        root = ceil_root_scaled(d)
        d = min(d, n+73+j*max(30, 6*root), n+Fraction(1,2)+67*root)
    return d

def construction(n, length, power, gap, tilt):
    """The continuous version of 10C, with free parameters."""
    j = (n-1)//2-power*(length-1)
    assert j >= 1
    eta, beta, pi = arb(gap), arb(tilt), arb.pi()
    assert 0 < eta < arb(1)/2 and beta > 0
    sine = (pi*eta).sin()
    q = (-beta).exp()
    # Exact sine recurrence and the circular moment estimate.
    s = (1-(pi/(j+2)).cos())/2
    moment = s/4
    normalizer = 1-moment*(1/eta**2+power*pi**2*(length**2-1)/3)
    assert normalizer > 0
    tail = (length*sine)**(-2*power)
    # On the wrapped part y-c >= -c, so the largest relative tilt is exp(beta*c).
    mass_outside = s/sine**2
    center = 1-eta
    w = ((beta*eta).cosh()*s*(eta/sine)**2
         + (beta*center).exp()*tail*mass_outside)/normalizer
    mean = center-w.sqrt()+q/(1-q)
    assert mean > 0
    return (w+q/(1-q)**2)/mean**2

def as_ball(value):
    return arb(value.numerator)/value.denominator

def floor_scaled(value, scale=100000):
    q = value.lower().fmpq()
    return scale*int(q.numer())//int(q.denom())

def ceil_scaled(value, scale=100000):
    return -floor_scaled(-value, scale)

def display(k, scale=100000):
    return f"{k//scale}.{k%scale:05d}"

if __name__ == "__main__":
    assert __debug__
    ctx.dps = 60
    prior_upper = table()
    for n in (10, 100, 1000, 10000, 1000000):
        d = obstruction(n)
        # The positive root of the small-budget quadratic obstruction.
        coeff = arb("8.1")
        root = (coeff+(coeff**2+12*(arb(n)+arb("0.5"))**2).sqrt())/2
        d_upper = min(as_ball(d).upper(), root.upper())
        upper_a = (d_upper/n)**2
        lower_v = 1/upper_a
        if n == 10:
            tree = arb(check_sign_tree(10))/10**8/arb.pi()**2
            lower_v, upper_a = tree, 1/tree
        candidates = [arb(1)/n]
        if n <= 60:
            candidates.append(as_ball(prior_upper[n]))
        if n >= 60:
            candidates.append(as_ball(prior_upper[60]))
        if n-1 in WITNESSES:
            base = certified(n-1, *WITNESSES[n-1])/(n-1)**2
            # Convolution with an independent exponential improves SCV.
            candidates.append(base/(1+base))
        for spec in CONSTRUCTIONS.get(n, []):
            try:
                candidates.append(construction(n, *spec))
            except AssertionError:
                print("Rejected construction parameters", n, spec)
        if n == 10000:
            with ctx.workdps(650):
                candidates.append(window_moments(n, 24, 9, "0.033433333", "25.25"))
        v = min(candidate.upper() for candidate in candidates)
        lower_a = (1+(1-v).sqrt())/(2*v*n*n)
        print(n, display(floor_scaled(lower_v)), display(ceil_scaled(n*n*v)),
              display(floor_scaled(lower_a)), display(ceil_scaled(upper_a)))

