# Claude replay of G13a: (1) theta_c, theta_d, 4x*^2/v0 with x* = argmin of V_hole = 2U_sigma - 2x^2/v0 (Codex equilibrium solver);
# (2) exact Jacobi coefficients at k = 240 (certified Codex 12P routine) vs phi(theta) table; m_cover, m*.
from pathlib import Path
import sys, numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import ellipeinc, ellipkinc
sys.path.insert(0, str(next(Path(__file__).resolve().parents[1].glob('07_*'))))
from r11b_fit import equilibrium, V0, C, D
c, d, y, bc, lam, integral = equilibrium(V0)
# Integrate the saturated core in closed form so quadrature does not
# sample the moving logarithmic singularity as x varies.
def core_log_potential(x):
    return (c+x)*np.log(c+x) + (c-x)*np.log(c-x) - 2*c

def core_log_derivative(x):
    return np.log((c+x)/(c-x))

# The equilibrium integral accepts the integrand on both pieces. Subtract
# its contribution on the core using a cutoff strictly before the band.
def band_integral(f):
    return integral(lambda t: f(t) if t > c else 0.)

def hole_potential(x):
    u = core_log_potential(x) + band_integral(lambda t: np.log(t*t-x*x))
    return 2*u - 2*x*x/V0

def hole_derivative(x):
    derivative = core_log_derivative(x) + band_integral(lambda t: 2*x/(x*x-t*t))
    return 2*derivative - 4*x/V0

x_star = brentq(hole_derivative, 0.5, 0.95)
print(f"theta_c = {C*C/V0:.12f} (G13a 1.319822318171)  theta_d = {D*D/V0:.12f} (G13a 1.412202007596)")
print(f"x* = {x_star:.10f} (G13a 0.7960961265)   4x*^2/v0 = {4*x_star**2/V0:.8f} (G13a 3.46687401)   V_hole(0) > V_hole(x*): {hole_potential(0) > hole_potential(x_star)}")
from r12p_sos_arb import jacobi, K
eta = [float(e.mid()) for e in jacobi()]            # eta_m / V, m = 0..N
Vk = 175.1664764807894715672958395
phi = lambda m: eta[m] * Vk / K**2
for th in (1.6, 1.75, 1.9, 1.95):
    m = int(round(th * K)); print(f"theta={th}: eta_m/k^2 at m={m},{m+1}: {phi(m):.5f} / {phi(m+1):.5f}")
inc = [(eta[i+1] - eta[i]) for i in range(len(eta) - 2)]
mstar = next(i for i in range(K, len(inc)) if inc[i] > 1)
r_ = 482; mcov = next(m for m in range(K, len(eta)) if 2*np.sqrt(Vk*(1 + eta[m])) > r_)
print(f"k=240: m_cover={mcov}, first increment violation m*={mstar}, theta_d*k={D*D/V0*K:.1f}; max increment/(kV) = {max(inc)/K:.4f}")
