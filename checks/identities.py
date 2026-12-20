"""Exact algebra for the fixed scalar-input system. No legacy imports.

Run with Python 3 and SymPy. Numerical ODE integration is unnecessary.
The checks verify identities and rational bounds, not the quantifiers of STLC.
"""
import sympy as sp

R = sp.Rational
x, c, y, u = sp.symbols("x c y u", real=True)
theta = (1 + u) / 2
q = 2 * x**2 * c + y
Q = theta * q**2
J = x**2 * y**2
velocity = [u, (1-u)*x, theta*x*c, Q-J]


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def equal(lhs, rhs=0):
    difference = sp.cancel(lhs - rhs)
    if difference != 0:
        difference = sp.simplify(difference)
    if difference != 0:
        raise AssertionError(difference)


def derivative(expr):
    return sum(v * expr.diff(k) for k, v in zip((x, c, y), velocity))


def projection():
    r = c + x**2/2
    s = r**2 - c**2/2 - 2*y
    equal(derivative(r), x)
    equal(derivative(s), x**3)
    equal(derivative(y-c**2/4), u*x*c)
    rr, ss = sp.symbols("R S")
    cc = rr - x**2/2
    yy = (rr**2 - cc**2/2 - ss)/2
    qq = q.subs({c: cc, y: yy})
    H = sp.integrate(qq**2 / 2, x)
    equal(H.subs(x, 0))
    # Pull back the primitive before differentiating along the full field.
    equal((Q - J - derivative(H.subs({rr: r, ss: s}))).diff(u))
    b = sp.Symbol("b", positive=True)
    for sign in (-1, 1):
        for j in (1, 3):
            equal(2*sp.integrate((sign*x)**j, (x, 0, b)),
                  sign*b**(j+1)*R(2, j+1))
        # Cubic moment of triangles of signed areas w,w,-2w.
        equal(2*sign*b**2/2 - sign*(2*b)**2/2, -sign*b**2)
    for v, parity in zip(velocity, (1, -1, -1, 1)):
        equal(v.subs(x, -x), parity*v)
    dilation = {x: b*x, c: b**2*c, y: b**4*y}
    for v, power in zip(velocity[:3]+[Q, J], (1, 2, 4, 9, 11)):
        equal(b*v.subs(dilation, simultaneous=True), b**power * v)
    equal(-(b**2-x**2).diff(x), 2*x)  # exact padding, middle leg
    print("Projection, constant input field, moments, reflection, dilation and padding OK")


def rank_at_zero():
    # Compute brackets directly in (x,c,y,z), before the moment change.
    z = sp.Symbol("z", real=True)
    state = sp.Matrix([x, c, y, z])
    f = sp.Matrix(velocity).subs(u, 0)
    g = sp.Matrix(velocity).diff(u)

    def bracket(A, B):
        return (B.jacobian(state)*A - A.jacobian(state)*B).expand()

    H = bracket(g, f)
    B = bracket(g, bracket(g, H))
    last = bracket(B, bracket(B, f))
    columns = sp.Matrix.hstack(g, H, B, last).subs(dict.fromkeys(state, 0))
    check(columns == sp.diag(1, 1, -3, 9), "four bracket directions")
    check(last.subs(x, 0) == sp.Matrix([0, 0, 0, 9]), "hyperplane restriction")
    print("Bracket lengths 1,2,4,9: determinant", columns.det())


def loops():
    b = sp.Symbol("b", positive=True)
    # From 0 to -b at speed -1, then forward with c=-b^2.
    y1 = sp.integrate(-b**2*x, (x, -b, x))
    q1 = q.subs({c: -b**2, y: y1})
    equal(2*sp.integrate(q1**2, (x, -b, 0)), R(4, 3)*b**9)
    equal(2*sp.integrate(x**2*y1**2, (x, -b, 0)), R(4, 105)*b**11)
    y0 = y1.subs(b, 4)
    equal(y0.subs(x, 1), 120)
    P0 = sp.integrate(q1.subs(b, 4)**2, (x, -4, 1))
    equal(P0, R(564160, 3))
    J0 = sp.integrate(x**2 * y0**2, (x, -4, 1))
    print(f"Positive loop (P,J) = (4/3,4/105) at scale 1. Startup (P,J) = ({P0},{J0})")

    # Rational arithmetic in s = log X and w = exp(-s/2). D means d/ds.
    s, w = sp.symbols("s w", real=True)
    X = w**-2
    C = -(16 + 6*s)*w**5
    Phi = (56 + 12*s)*w
    Y = Phi + C**2/4
    p = (34 + 15*s)*w**9/2
    def D(f):
        return f.diff(s) - w*f.diff(w)/2
    equal(D(X), X)
    equal(D(C), 2*X**2*p)
    equal(D(Phi), X**2*C)
    equal(2*D(Phi/w), (2*X**2*C+Phi)/w)
    equal(D(Y), (1+p)*X**2*C)
    equal(C.subs({s: 0, w: 1}), -16)
    equal(Y.subs({s: 0, w: 1}), 120)
    scaled_q = sp.cancel((2*X**2*C+Y)/w)
    equal(scaled_q, 24 + (16+6*s)**2*w**9/4)
    # Integrate the nonconstant exponential-polynomial remainder on [0,infinity).
    tail = sp.Poly(sp.expand((1+p)*scaled_q**2-576), s, w)
    exact = P0
    for (j, m), coeff in tail.terms():
        check(m > 0 and coeff > 0, "decay/sign of a remainder monomial")
        exact += coeff*sp.factorial(j)*R(2, m)**(j+1)
    elementary = P0 + (18*88**2-576)*R(2, 7)
    check(exact < elementary < 228000, "uniform bound for P")
    print(f"Half-path P - 576 L <= {exact} < {elementary} < 228000")
    # Leading part of the outbound negative integral and return.
    equal(D(X**2 * (72*s**2 + 600*s + 1268)), X**3 * Phi**2)
    equal(X**3 * Phi**2 / 3, X**2 * (48*s**2 + 448*s + R(3136, 3)))
    equal(R(576, 120), R(24, 5))
    # Full family 0<T<=1/8, a=T/8, L=16/a^2, b=a exp(-L).
    Lmin = 16*64**2
    check(228000 - 192*Lmin < -1, "strict negative displacement")
    check(R(1, 2)+R(6, 1+Lmin) < R(2, 3), "time budget")
    print(f"L >= {Lmin}: half-height / b^9 < -1, reflected time < 2T/3")


def smooth_weight():
    U, D, delta = sp.symbols("U D delta", positive=True)
    Ux = 1/(2+sp.log(1+x**2/delta**2)/2)
    equal(-x*Ux.diff(x), x**2*Ux**2/(x**2+delta**2))
    W = U - x**2/2
    F = -x*W*y**2
    # Along the trajectory, x * U'(x) = -D.
    Fdot = derivative(F) - u*D*F.diff(U)/x
    density = Q-J+Fdot
    equal(density.diff(u, 2))
    fwd = density.subs(u, 1)
    bwd = density.subs(u, -1)
    equal(fwd, q**2-W*y*q+D*y**2)
    equal(bwd, (U-5*x**2/2-D)*y**2)
    equal(fwd, (q-W*y)**2/2 + q**2/2 + (D-W**2/2)*y**2)
    equal(fwd, (3*q-2*W*y)**2/12 + q**2/4 + (D-W**2/3)*y**2)
    equal(q**2/2-y**2/4+2*x**4*c**2, (2*x**2*c+y/2)**2)
    equal(q**2/2-y**2/8-(q**2/8+y**2/16-3*x**4*c**2/2),
          R(3,4)*(2*x**2*c+y/2)**2)
    check(3*R(1, 8)**2+R(1, 8) <= R(1, 5), "U lower bound")
    check(3*R(1, 16)**2+R(1, 8) <= R(1, 7), "strengthened U lower bound")
    equal(R(2)*sp.integrate((2*x)**2, (x, 0, 1)), R(8, 3))
    equal(R(8, 3)/2**6, R(1, 24))
    equal(R(8, 3)/2**5, R(1, 12))
    eta = sp.Symbol("eta", positive=True)
    equal(Q+derivative(-eta*x*y**2), theta*(q**2-eta*y*q)+(1-theta)*eta*y**2)
    print("Smooth weight, two endpoint comparisons, small amplitudes and 1/12 factor OK")


def control_sets():
    M, v, w, h, vp, vm = sp.symbols("M v w h v_plus v_minus", positive=True)
    variance = sp.integrate((v-w)**2, (v, 0, M), (w, 0, M))/(2*M)
    equal(variance, M**3/12)
    equal(R(1, 16)*R(1, 8)/12, R(1, 1536))
    equal(R(4, 3)*1536*2**7, 2**18)
    # vm is the absolute value of the negative speed.
    D = (1/vp+1/vm)/2
    equal(h/vp + 2*h/vm + h/vp, 4*D*h)
    for power in (1, 3):
        equal(sp.integrate(x**power, (x, -h, h))*(1/vp+1/vm))
        equal(sp.integrate(x**power, (x, 0, h))*(1/vp+1/vm),
              2*D*h**(power+1)/(power+1))
    equal(2*(w**2/(2*D))-(2*w)**2/(2*D), -w**2/D)
    print("Endpoint-gap constants, asymmetric triangle and padding OK")


def area_and_entry():
    V, U, D, alpha, gamma = sp.symbols("V U D alpha gamma", real=True)
    W = alpha*V + D
    Vdot = -(5+u)*x/6
    Wdot = alpha*Vdot - gamma*U**2*u/x
    density = Q-alpha*J + W*derivative(-x*y**2) - x*y**2*Wdot
    equal(density.subs(u, 1), (q-W*y/2)**2+(gamma*U**2-W**2/4)*y**2)
    equal(density.subs(u, -1), (alpha*(V-x**2/3)+D-gamma*U**2)*y**2)
    v = R(1, 32)
    early = 2*(1+v)**2+v+v**2/2
    check(early < R(9, 4) < R(19, 8), "two separated averages")
    m = R(5, 96)
    equal(9*4/m, R(3456, 5))
    check(R(1, 4)+m**2 < 1, "D >= U^2/2")
    check(R(64**2, 8) > 8/m and R(64**2, 2) > 72/m, "inner scale")
    T = sp.Symbol("T", positive=True)
    equal(sp.limit(T**2*9*R(24, 5)/((1-T**2)*T/4)**2, T, 0), R(3456, 5))
    print("Remaining area, observed entry, inner scales and 3456/5 rate OK")


def piecewise():
    A, B, C, E, v = sp.symbols("A B C E v", positive=True)
    tv = (1+v)/2
    # On a constant forward piece c = C + (1-v)/(2v) x^2.
    cv = C + (1-v)/(2*v)*x**2
    yv = A + tv/v*(C*x**2/2 + (1-v)/(8*v)*x**4)
    equal(v*cv.diff(x), (1-v)*x)
    equal(v*yv.diff(x), tv*x*cv)
    qv = 2*x**2*cv+yv
    for j in range(3):
        equal(sp.expand(qv).coeff(x, 2*j),
              (1+4*j*v/tv)*sp.expand(yv).coeff(x, 2*j))
    equal(sp.expand(yv.subs(v, 1)).coeff(x, 4))
    equal(derivative(x*y**2), theta*y*q-(1-theta)*y**2)
    for r in (1, 2):
        determinant = sp.Matrix([[R(4*j+1, 2)**i for j in range(r+1)]
                                 for i in range(r+1)]).det()
        equal(determinant, (2 if r == 1 else 16))
        print(f"r={r}: Vandermonde det={determinant}, piece exponents "
              f"{2+R(2,r)} and {2+R(3,r)}")
    # Bang-bang overshoot. E is the positive jump of C, B the right node.
    peak_sq = B**2+E
    equal(C + peak_sq-B**2, C+E)
    equal(C*(peak_sq-A**2)/2, C*(B**2-A**2)/2+C*E/2)
    # Piecewise linear interpolant in X^2. Complete its square contribution.
    p = E/(B**2-A**2)
    curve = C + p*(x**2-A**2)
    equal(curve.subs(x, B), C+E)
    equal((1+p)*x*curve, x*curve+(curve**2/4).diff(x))
    equal((1+2*p)*(B-A), B-A+2*E/(B+A))
    print("Constant-piece coefficient ratios, energy identity and both cell rules OK")


if __name__ == "__main__":
    projection()
    rank_at_zero()
    loops()
    smooth_weight()
    control_sets()
    area_and_entry()
    piecewise()
    print("All symbolic and rational checks passed.")
