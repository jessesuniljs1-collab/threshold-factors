"""Outward-rounded exact-moment check for a windowed sine harmonic density."""
from math import factorial
from flint import acb, arb, arb_poly, ctx

def window_moments(n, length, power, gap, tilt):
    j = (n-1)//2-power*(length-1)
    assert j >= 1
    eta, beta = arb(gap), arb(tilt)
    assert 0 < eta < arb(1)/2 and beta > 0
    coeff = arb_poly([arb.sin_pi(arb(i)/(j+2)) for i in range(1, j+2)])
    window = arb_poly([arb(1)/length]*length)**power
    amplitude = (coeff*window).coeffs()
    correlation = (arb_poly(amplitude)*arb_poly(amplitude[::-1])).coeffs()
    length = len(amplitude)
    m = [correlation[length-1]*factorial(d)/beta**(d+1) for d in range(3)]
    a = acb(0, 2*arb.pi()*eta).exp()
    phase = acb(1)
    for k in range(1, length):
        phase *= a
        pole = 1/acb(beta, -2*k*arb.pi())
        value = phase*(2*correlation[length-1+k])
        for d in range(3):
            value *= pole
            m[d] += value.real*factorial(d)
    m0, m1, m2 = m
    assert min(m) > 0
    variance = m2*m0/m1**2-1
    assert variance > 0
    return variance

# Each proposal records (window length, power, boundary gap, tilt).
PROPOSALS = [(24, 9, "0.033433333", "25.25"),
             (36, 17, "0.02376380", "21.96883"),
             (30, 8, "0.024", "23"),
             (43, 9, "0.017", "23"),
             (49, 6, "0.014", "23"),
             (60, 7, "0.013", "23"),
             (84, 5, "0.010", "23")]

if __name__ == "__main__":
    ctx.dps = 650
    for proposal in PROPOSALS:
        print(proposal, (10000**2*window_moments(10000,*proposal)).str(19))

