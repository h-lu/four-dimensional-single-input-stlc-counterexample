"""Independent finite-loop check. Run with python-flint 0.9.0.

For X_i=exp(i*h) store the sequence sum_m exp(m*i*h/2)*p_m(i).
All coefficients and exponentials are Arb real balls. Cost bounds concern
a finite mesh in exact real arithmetic. They do not prove asymptotics.
"""
from functools import cache
from math import comb
from flint import arb, arb_poly as Poly, ctx

ctx.prec = 256
index = Poly([0, 1])


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


class Seq:
    def __init__(self, x, m=0):
        self.terms = x if isinstance(x, dict) else {m: Poly(x)}

    def __add__(self, other):
        if not isinstance(other, Seq):
            other = Seq(other)
        result = self.terms.copy()
        for k, v in other.terms.items():
            result[k] = result.get(k, Poly()) + v
        return Seq(result)

    __radd__ = __add__

    def __mul__(self, other):
        if not isinstance(other, Seq):
            other = Seq(other)
        result = {}
        for m, p in self.terms.items():
            for k, v in other.terms.items():
                result[m+k] = result.get(m+k, Poly()) + p*v
        return Seq(result)

    __rmul__ = __mul__

    def at(self, i, h):
        return sum(p(i)*(h*i*m/2).exp() for m, p in self.terms.items())


def summation(n, h):
    @cache
    def moment(m, j):
        # Sum i^j q^i, 0 <= i < n. Telescope (i+1)^(j+1)-i^(j+1)
        # for q=1, and i^j-(i-1)^j with geometric weights otherwise.
        if m == 0:
            return (arb(n)**(j+1)-sum(comb(j+1, k)*moment(0, k)
                                     for k in range(j)))/(j+1)
        q = (m*h/2).exp()
        diff = sum((-1)**(j-k+1)*comb(j, k)*moment(m, k) for k in range(j))
        return (diff+(-1)**j-(n-1)**j*(m*h*n/2).exp())/(1-q)

    def total(f):
        return sum(a*moment(m, j) for m, p in f.terms.items()
                   for j, a in enumerate(p.coeffs()))
    return total


def backsolve(loss, n, h, fn):
    # Solve F_i-exp(-h/2) F_{i+1}=loss_i using the finite inverse
    # of (1-q)-q*Delta on polynomials, Delta p(i)=p(i+1)-p(i).
    particular = {}
    for m, p in loss.terms.items():
        q = ((m-1)*h/2).exp()
        acc = Poly()
        for j in range(p.degree()+1):
            acc += p*(q**j/(1-q)**(j+1))
            p = p(index+1)-p
        particular[m] = acc
    f = Seq(particular)
    return f + Seq((fn-f.at(n, h))*(-n*h/2).exp(), 1)


def check_sums():
    # Compare with elementwise sums on a short mesh. Include growing,
    # constant and decaying weights, then check every recurrence step.
    n, h = 11, arb(1)/8
    total = summation(n, h)
    for m in (-18, -9, 0, 1, 4, 6):
        for j in range(7):
            seq = Seq(index**j, m)
            direct = sum(seq.at(i, h) for i in range(n))
            error = total(seq)-direct
            require(error.contains(0) and abs(error) < arb(10)**(-45),
                    "weighted moments")
    forcing = Seq(1+index)+Seq(index**2, -9)
    f = backsolve(forcing, n, h, arb(7))
    expected = arb(7)
    for i in reversed(range(n+1)):
        error = f.at(i, h)-expected
        require(error.contains(0) and abs(error) < arb(10)**(-45),
                "terminal recurrence")
        if i:
            expected = expected*(-h/2).exp()+forcing.at(i-1, h)
    print("Weighted sums and backward solution agree with direct short sums.")


def startup(y_goal):
    # For target (1,-16,y_goal) the extra signed area is w>0.
    require(y_goal > 120, "sign of startup correction")
    w = (2*y_goal-240).sqrt()
    x = c = y = P = time = arb(0)
    for end in [-4, 0, w.sqrt(), 0, w.sqrt(), 0, -(2*w).sqrt(), 0, 1]:
        end = arb(end)
        time += abs(end-x)
        if end > x:
            # theta=1: q=A+B X^2 along the forward piece.
            A, B = y-c*x*x/2, 5*c/2
            P += A*A*(end-x) + 2*A*B*(end**3-x**3)/3 + B*B*(end**5-x**5)/5
            y += c*(end*end-x*x)/2
        else:
            require(end < x, "ambiguous ramp")
            c += x*x-end*end
        x = end
    require((c+16).contains(0) and (y-y_goal).contains(0), "startup moments")
    return time, P


def case(r, n):
    T, a, L = arb(1)/8, arb(3)/100, arb(8192)
    h, b = L/n, a*(-L).exp()
    R = h.exp()
    D = R*R-1
    total = summation(n, h)
    # v=X/X_i, t=v^2-1.  Cbar = X_i^(5/2) C = c0+slope*t.
    # e = Delta_i / X_i^2. On a forward piece dYbar/dt=(1+p) Cbar / 2.
    c0 = Seq(-16-index*(6*h))
    delta = c0*(-1) + (c0+(-6*h))*(-5*h/2).exp()
    e = delta*Seq(1, -9)
    slope = Seq(0) if r == 1 else delta*(1/D)
    p = Seq(0) if r == 1 else e*(1/D)
    t_end = e+D if r == 1 else Seq(D)
    y1, y2 = (p+1)*c0*(arb(1)/2), (p+1)*slope*(arb(1)/4)
    fn = 56+12*L
    loss = (y1+y2*t_end)*t_end*(-1)
    F = backsolve(loss, n, h, fn)
    require((F.at(n, h)-fn).contains(0), "terminal value")
    for i in (0, 1, n//2, n-1):
        residual = F.at(i, h)-(-h/2).exp()*F.at(i+1, h)-loss.at(i, h)
        require(residual.contains(0) and abs(residual) < arb(10)**(-45),
                "scaled recurrence")
    y = [F, y1, y2]
    g = [F+c0*2, y1+(c0+slope)*2, y2+slope*2]
    # Integrate (v^2-1)^j in v from 1 to R, exactly as a polynomial.
    I = [sum((-1)**(j-k)*comb(j, k)*(R**(2*k+1)-1)/(2*k+1)
             for k in range(j+1)) for j in range(6)]

    def integral_square(poly, times_v2=False):
        return sum(x*z*(I[i+j]+(I[i+j+1] if times_v2 else 0))
                   for i, x in enumerate(poly) for j, z in enumerate(poly))

    duration, P0 = startup(F.at(0, h))
    P_hi = P0+total((p+1)*integral_square(g))
    if r == 1:
        # On the overshoot g is affine in t. Bound its square by
        # the sum of its endpoint squares and width by e/(2R).
        left, right = g[0]+g[1]*D, g[0]+g[1]*t_end
        P_hi += total(e*(left*left+right*right)*(1/(2*R)))
    # Keep only main intervals and final return in b^2 J.
    b2J_lo = a*a*fn*fn/3 + total(Seq(b*b, 4)*(p*2+1)*integral_square(y, True))
    # Extra time on the mesh is bounded by sum Delta_i <= 16.
    time_hi = 4*a+2*b*(duration+15)
    gap = P_hi-b2J_lo
    cutoff = -1470811 if r == 1 else -2035031
    require(time_hi < arb(121)/1000 < T and gap < cutoff and P_hi > 0,
            "time or cost")
    print(f"r={r} n={n}  Y(1)={F.at(0,h).str(13)}")
    print(f"  P upper {P_hi.str(14)}   b^2 J lower {b2J_lo.str(14)}")
    print(f"  half z/b^9 upper {gap.str(13)}   full time upper {time_hi.str(12)}")


if __name__ == "__main__":
    check_sums()
    case(1, 2**25)
    case(2, 2**19)
