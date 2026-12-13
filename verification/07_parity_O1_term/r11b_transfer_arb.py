"""Outward-rounded constants for the parity transfer bounds."""
from flint import acb, arb, ctx

assert __debug__
ctx.dps = 80

# These centers and their 1e-55 guards are certified by round 10B.
def enclosed(center):
    return arb(center + " +/- 1e-55")

v = enclosed("0.73122823726003406647310242828485394627550467630371102654")
c = enclosed("0.98239062862609340225465374059900235894669450648999624924")
d = enclosed("1.01618993533187537961111648892393933312511280533109352769")
y = enclosed("0.82694353849456488009601389819042142674197057842117175200")
m = enclosed("0.96673918375825722841856451063408784516722266752693654835")
ell = enclosed("0.07945589727279712997107067853140564343117990346938473401")


q = m*m
n = 1-q
a = 1-acb(q).elliptic_e().real/acb(q).elliptic_k().real
assert a < q
curvature = 4/v*(y*y+d*d*a)/((y*y+c*c)*(y*y+d*d)).sqrt()
laplace = 2*ell*(2*(2*arb.pi()/curvature).sqrt()).log()
parity_proposal = v/2-2*ell*y.log()
assert arb("0.1406069") < laplace < arb("0.1406072")
assert arb("0.39581035650") < parity_proposal < arb("0.39581035652")

def hull(lo, hi):
    return lo.union(hi)

# Use exactly the known mass 1-c in the band. The two kernels
# are decreasing there since c>y and x>0. The saturated integrals
# are logarithms. All panel endpoint and arithmetic errors are enclosed.
assert c > y
band_im = (1-c)*hull(d/(d*d+y*y), c/(c*c+y*y))
im = 2*y.log()+((c*c+y*y)/(y*y)).log()/2+band_im

num_panels = 1000
smallest, largest = None, None
for index in range(num_panels):
    left = c+(d-c)*index/num_panels
    right = c+(d-c)*(index+1)/num_panels
    x = hull(left, right)
    re = 2*x.log()+((x+c)/x).log()+(1-c)*hull(1/(x+d), 1/(x+c))-2*x/v
    split = v-(im-re)*v*v/(2*(x*x+y*y))
    assert arb("0.392") < split < arb("0.400")
    smallest = split.lower() if smallest is None else min(smallest, split.lower())
    largest = split.upper() if largest is None else max(largest, split.upper())

print("2 ell A_lap",laplace.str(18))
print("proposed parity split",parity_proposal.str(18))
print("bounds for transfer split",smallest.str(10),largest.str(10))

# Isolate the value of the transfer at x=1. This does not pick
# the effective x for the optimal stencil. Integrate in elliptic
# amplitude to avoid any inverse square root at the band edges.
panels = 4096
step = arb.pi()/(2*panels)

def density_at(index):
    if index == 0:
        return arb(0)
    if index == panels:
        return arb(1)
    phi = acb(step*index)
    return 4*d/(arb.pi()*v)*(acb.elliptic_e_inc(phi,n).real
                              - a*acb.elliptic_f(phi,n).real)

value = arb(0)
rho_left = arb(0)
for index in range(panels):
    phi = hull(step*index, step*(index+1))
    rho_right = density_at(index+1)
    sine = phi.sin()
    cosine = phi.cos()
    root = (1-n*sine*sine).sqrt()
    t = d*root
    jac = d*n*sine*cosine/root
    kernel = t/(t*t+y*y)-1/(1+t)
    value += hull(rho_left,rho_right)*kernel*jac*step
    rho_left = rho_right
q_minus_f = (c*c+y*y).log()/2 + y.log() - (1+c).log() + 2/v + value
at_one = v-q_minus_f*v*v/(2*(1+y*y))
assert at_one > parity_proposal
assert arb("0.395818") < at_one < arb("0.395822")
print("transfer evaluated at x=1", at_one.str(12))
