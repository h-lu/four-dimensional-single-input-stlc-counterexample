"""Independent numerical stress test of the two finite meshes.

No giant coordinates or tiny physical heights are formed. All costs use
the half-path normalization z_half / b^9 = P - b^2 J. For a cell based at
X_i = exp(s_i), integrate in v = X / X_i with Cbar = X_i^(5/2) C and
Ybar = sqrt(X_i) Y. The Gauss rule integrates polynomials of degree <= 11.
The entire numerical test uses binary64 and is not an interval certificate.
"""
from math import copysign, exp, expm1, log, log10, sqrt
import numpy as np

NODES, WEIGHTS = np.polynomial.legendre.leggauss(6)
NODES, WEIGHTS = (NODES+1)/2, WEIGHTS/2


def startup(target):
    """Nine-piece moment steering to (1,-16,target), evaluated from the ODE."""
    r = -16.0
    s = (-16+0.5)**2-16**2/2-2*target-0.25
    difference = s-r*abs(r)/2
    w = -copysign(sqrt(abs(difference)), difference)
    route = []
    for area in (r, w, w, -2*w):
        route.extend([copysign(sqrt(abs(area)), area), 0.0])
    route.append(1.0)
    x = c = y = P = J = duration = 0.0
    for end in route:
        length = abs(end-x)
        u = copysign(1.0, end-x)
        theta = (1+u)/2
        def state(t):
            primitive = x*t+u*t*t/2
            return x+u*t, c+(1-u)*primitive, y+theta*c*primitive
        xx, cc, yy = state(length*NODES)
        P += length*theta*float(WEIGHTS @ (2*xx**2*cc+yy)**2)
        J += length*float(WEIGHTS @ (xx**2*yy**2))
        x, c, y = state(length)
        duration += length
    if max(abs(x-1), abs(c+16), abs(y-target)) > 2e-10:
        raise ArithmeticError("endpoint error in initial steering")
    return P, J, duration


def mesh(order, n, L=8192.0, a=0.03, T=0.125):
    h = L/n
    R = exp(h)
    dx2 = expm1(2*h)
    # Traverse cells in reverse order from the prescribed upper endpoint.
    F_after = 56+12*L
    P = 0.0
    b2J = a*a*F_after**2/3  # return at u=-1
    extra = worst = 0.0
    # Keep the exp(-j*h/2) weights away from underflow within each block.
    block = min(65536, max(1, int(4/h)))
    for right in range(n, 0, -block):
        left = max(0, right-block)
        j = np.arange(right-left, dtype=np.float64)
        s = (left+j)*h
        r = 16+6*s
        delta = -r*expm1(-2.5*h)-6*h*exp(-2.5*h)  # X_i^(5/2) Delta_i
        small = np.exp(-4.5*s)
        neg_scale = a*a*np.exp(-2*(L-s))
        if order == 1:
            t = p = 0.0
            distance_sq = dx2+delta*small
            top = np.sqrt(1+distance_sq)
            back = delta*small/(top+R)
            extra += float(np.sum(2*delta*np.exp(-3.5*s)/(top+R)))
        else:
            t = delta/dx2
            p = t*small
            distance_sq = dx2
            top = R
            extra += float(np.sum(2*t*expm1(h)*np.exp(-3.5*s)))
        # Change on the whole cell, from the ODE for y on its forward part.
        change = (1+p)*distance_sq*(-r/2+t*distance_sq/4)
        weights = np.exp(-j*h/2)
        F = (F_after*exp(-len(j)*h/2)-np.cumsum((weights*change)[::-1])[::-1])/weights
        Fnext = np.concatenate((F[1:], [F_after]))
        worst = max(worst, float(np.max(abs(F+change-exp(-h/2)*Fnext))))
        F_after = float(F[0])
        width = distance_sq/(top+1)
        for node, weight in zip(NODES, WEIGHTS):
            offset = node*width
            nu = offset*(2+offset)
            C = -r+t*nu
            Y = F+(1+p)*nu*(-r/2+t*nu/4)
            P += float(np.sum(weight*width*(1+p)*(2*(1+nu)*C+Y)**2))
            b2J += float(np.sum(weight*width*(1+2*p)*neg_scale*(1+nu)*Y**2))
        if order == 1:
            # Ybar on the short backward part equals exp(-h/2) Fnext.
            integral_v2 = back*(top*top+top*R+R*R)/3
            b2J += float(np.sum(neg_scale*exp(-h)*Fnext**2*integral_v2))
    P0, J0, duration0 = startup(F_after)
    P += P0
    # exp(-2 L) may round to zero. Its omitted contribution is nonnegative.
    b2J += a*a*exp(-2*L)*J0
    # Use exp(-L) <= 1/(1+L) to check the physical time with slack.
    time_cap = 4*a+2*a*(duration0-1+extra)/(1+L)
    if not (P > 0 and P < b2J and worst < 1e-6 and time_cap < T):
        raise ArithmeticError((order, P, b2J, worst, time_cap))
    log_depth = 9*(log(a)-L)/log(10)+log10(2*(b2J-P))
    print(f"r={order}, n={n}, h={h:.9g}, Y(1)={F_after:.8f}, time cap={time_cap:.8f}")
    print(f"  P={P:.3f}, b^2 J={b2J:.3f}, half z/b^9={P-b2J:.3f}")
    print(f"  log10(-z_loop)={log_depth:.5f}, max normalized join error < 1e-6")


if __name__ == "__main__":
    print("Floating-point illustration only. T=1/8, a=0.03, L=8192.")
    mesh(1, 2**25)
    mesh(2, 2**19)
