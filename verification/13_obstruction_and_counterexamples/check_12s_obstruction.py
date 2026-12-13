# Claude replay of G12s item 5: exact rational check that G12a (A),(B) and G12o (all gauges) reject the 11A six-node obstruction.
from fractions import Fraction as F
from sympy import Matrix, Rational, symbols, solve
assert __debug__
a = [F(1,2), F(39,8), F(21)]            # squared nodes (nodes are +-sqrt(a))
w = [F(1272,1435), F(512,4515), F(1,5289)]  # pair masses
print("total mass", sum(w))
assert sum(w) == 1 and min(w) > 0
mu = lambda s: sum(wi * ai**s for wi, ai in zip(w, a))   # E[x^{2s}]
dfact = lambda n: 1 if n <= 0 else n * dfact(n - 2)
print("moments mu_s vs (2s-1)!!:", [(mu(s), dfact(2*s-1)) for s in range(5)])
assert [mu(s) for s in range(4)] == [1, 1, 3, 15]
mom = lambda n: 0 if n % 2 else mu(n // 2)
def H(n):
    if n == 0: return Rational(1)
    return Matrix(n, n, lambda i, j: Rational(mom(i + j).numerator, mom(i + j).denominator)).det()
eta = [H(n+1) * H(n-1) / H(n)**2 for n in range(1, 6)]
print("eta_1..eta_5 =", eta)
assert eta == [1, 2, 3, Rational(53, 16), Rational(273, 16)]
V = 1
c = [(2*s+1)*V*mu(s) - mu(s+1) for s in range(3, 11)]
print("c_3..c_10 =", c)
# (A): largest m with eta_{i+1}-eta_i <= V for 3<=i<=m-1
e = {i+1: eta[i] for i in range(5)}; e[0] = 0
m = 3
while m < 5 and e[m+1] - e[m] <= V: m += 1
print("(A): m =", m, " 4(V+eta_m) =", 4*(V + e[m]), " r^2 =", a[2], " pass:", 4*(V+e[m]) > a[2])
assert m == 4 and 4*(V+e[m]) < a[2]
t = symbols('t')
d4 = V + e[3] - e[4]; d6 = V + e[5]*t; d5 = V + e[4] - e[5]*t
detMS = (d4*d6 - Rational(1,4)*e[4]*e[5]*(t-1)**2).expand()
limit = Rational(23, 91)
assert d5.coeff(t) < 0 and d5.subs(t, limit) == 0
# The concave determinant is increasing throughout the feasible half-line.
assert detMS.diff(t, 2) < 0 and detMS.diff(t).subs(t, limit) > 0
assert detMS.subs(t, limit) == -Rational(98719, 23296)
print("M_L = d5 =", d5, "; feasible t <=", solve(d5, t))
print("det M_S(t) =", detMS, "; roots", [r.evalf(6) for r in solve(detMS, t)])
print("det M_S(23/91) =", detMS.subs(t, Rational(23,91)))
