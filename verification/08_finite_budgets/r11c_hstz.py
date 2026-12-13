"""Replay HSTZ Tables 1 and 4 with outward-rounded Fourier moments."""
from flint import acb, arb, ctx
from itertools import combinations
from math import factorial

# Digit strings as printed, including 0.017601 and 0.498054.
ROWS = {

    41: (
        "0.291265",
        "0.10875 0.25643 0.40632 0.55879 0.71449 1.62759 1.22476 "
        "1.58186 1.70267 1.79788 1.90627 2.02352 2.14707 2.27531 "
        "2.40722 2.54211 2.67955 2.81924 2.96098 3.10469",
        "0.0011278",
    ),
    43: (
        "0.286709",
        "0.017601 0.15905 0.29899 0.44498 0.59176 0.74070 1.23092 "
        "1.58084 1.62373 1.69468 1.78474 1.88730 1.99909 2.12208 "
        "2.29038 2.30290 2.47864 2.61584 2.74717 2.88339 3.02186",
        "0.0010051",
    ),
    45: (
        "0.276478",
        "0.08675 0.22262 0.35787 0.498054 0.63799 1.08335 1.25082 "
        "1.58080 1.62305 1.69202 1.77581 1.87951 1.98293 2.09473 "
        "2.20973 2.32692 2.45504 2.57721 2.70603 2.83471 2.96499 3.09616",
        "0.00088322",
    ),
    47: (
        "0.283839",
        "0.11500 0.23946 0.37625 0.51191 0.64863 1.07858 1.23819 "
        "1.57945 1.61595 1.65715 1.76319 1.85467 1.95591 2.06011 "
        "2.16775 2.29640 2.37101 2.56629 2.62701 2.70473 2.92734 "
        "2.94086 3.11827",
        "0.00078490",
    ),
}

def half_last_digit(value):
    return arb(1) / (2 * 10**len(value.split(".")[1]))

def parameter(value, rounding_box):
    if rounding_box:
        return arb(value) + arb(0, half_last_digit(value).upper())
    return arb(value)

def moments(omega, phases, damping=arb(1), degree=2, flips=()):
    # P(z)=prod(1+e^(-2i phi)z). The missing factor 4^-L cancels.
    coeffs = [acb(1)]
    for number, phi in enumerate(phases):
        factor = acb(0, -2*phi).exp()
        if number in flips:
            factor = -factor
        extended = coeffs + [acb(0)]
        for index, coefficient in enumerate(coeffs, start=1):
            extended[index] += coefficient * factor
        coeffs = extended
    energy = sum(abs(a)**2 for a in coeffs)
    values = [energy/damping**(k+1) for k in range(degree+1)]
    for lag in range(1, len(coeffs)):
        cor = sum(a*b.conjugate() for a, b in zip(coeffs[lag:], coeffs))
        pole = 1 / acb(damping, -2*lag*omega)
        for power in range(degree+1):
            cor *= pole
            values[power] += 2*cor.real
    for power in range(degree+1):
        values[power] *= factorial(power)

    return values

def scv(moments):
    m0, m1, m2 = moments
    if m0 > 0 and m1 > 0 and m2 > 0:
        return m0*m2/m1**2-1
    return None

def rounding_box_lower(omega, phases):
    """Bound weighted amplitude perturbations in the real product expansion."""
    w, p = arb(omega), list(map(arb, phases))
    delta = [half_last_digit(phi) for phi in phases]
    omega_ratio = parameter(omega, True)/w
    beta = 1/omega_ratio
    beta_min = beta.lower()
    beta_error = abs(beta-1).upper()
    nominal = moments(w, p)
    mass, first, second = nominal
    center = first/mass
    centered_energy = second-first**2/mass

    def norms(values):
        total, linear, square = values[:3]
        return total.sqrt(), (square-2*center*linear+center**2*total).sqrt()

    reference = moments(w, p, beta_min, 4)
    t_norm, weighted_t_norm = norms(reference[2:])
    error0 = beta_error/2*t_norm
    error1 = beta_error/2*weighted_t_norm
    base0, base1 = norms(reference)
    cos_error = sum(step**2 for step in delta)/2
    error0 += cos_error*base0
    error1 += cos_error*base1
    for size in (1, 2):
        for flipped in combinations(range(len(phases)), size):
            factor = delta[flipped[0]]
            if size == 2:
                factor *= delta[flipped[1]]
            n0, n1 = norms(moments(w, p, beta_min, flips=flipped))
            error0 += factor*n0
            error1 += factor*n1

    # For k >= 3 the elementary symmetric sum is bounded by S^k/k!.
    step_sum = sum(delta)
    remainder = 2**len(phases)*step_sum**3*step_sum.exp()/6
    error0 += remainder/beta_min.sqrt()
    error1 += remainder*(2/beta_min**3-2*center/beta_min**2+
                         center**2/beta_min).sqrt()
    a0, a1 = mass.sqrt(), centered_energy.sqrt()
    assert a0 > error0 and a1 > error1
    mass_min, mass_max = (a0-error0)**2, (a0+error0)**2
    shift = (a0*error1+a1*error0+error0*error1)/mass_min
    variance_lower = (a1-error1)**2/mass_max-shift**2
    assert variance_lower > 0
    return (variance_lower/(center+shift)**2).lower()


if __name__ == "__main__":
    assert __debug__
    ctx.dps = 100
    for order, (omega, phases, published) in ROWS.items():
        assert len(phases.split()) == (order-1)//2
        nominal = scv(moments(arb(omega), list(map(arb, phases.split()))))
        rounded_table = parameter(published, True)
        if order >= 43:
            assert nominal > rounded_table
        else:
            assert abs(nominal-arb(published)) < half_last_digit(published)
        box = rounding_box_lower(omega, phases.split())
        print(order, "nominal", nominal.str(24), "Table 1", published)
        print("    rounded-parameter lower", box)
        if order >= 43:
            assert box > rounded_table

