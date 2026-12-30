"""Check the integral identities in the exact inverse theorem.

Run with Python 3.10+ and SymPy. Uses no floating-point operations.
All row operations take integer linear combinations. A successful reduction
of a target to zero certifies membership even if the rows are dependent.
"""
from functools import cache
from itertools import product

from sympy import Poly, ZZ, symbols

z, y, x = symbols("z y x")
w = z*(y+x**2) - x**3*y                     # [7]
v = z*(y*z+x**3) - x**2*y*w                # [13]
U = z*(z+x**2*y) - x**3*w                  # [3][11]
W = v*(z+x**2*y) - x**3*y*z                # [7][17]
c = y+x**2                                  # z*C

def poly(expr):
    return Poly(expr, z, y, x, domain=ZZ)

# The remaining six equations after the substitutions in the proof.
# In a Laurent ring a common monomial is a unit.
relations = [
    y**2*w+x**4-z*(z+x**2*y),              # (63,16,65)
    y**3*v+x**2*U-y*z**2*c,                # (117,44,125)
    w*U+x**2*y**3-y*z*(y*z+x**3),          # (77,36,85)
    c*W-z*w*(y*z+x**3),                    # (15,8,17)
    (y**2*w+x**2*z*U)*w-y*(z+x**2*y)*W,    # (21,220,221)
    c*v-z*(z+x**2*y),                      # (5,12,13)
]
R = [poly(expr).terms_gcd()[1] for expr in relations]
P = -R[0]
assert P.LM().exponents == (2, 0, 0) and P.LC() == 1

def pair(i):
    f = R[i].rem(P)
    assert f.degree(z) <= 1
    a = f.eval(z, 0)
    return a, f.eval(z, 1)-a

# If a+b*z = d+e*z = 0 then a*e-b*d = 0.
a, b = pair(1)
d, e = pair(5)
Q = poly((a*e-b*d).terms_gcd()[1].as_expr())
assert Q.LM().exponents == (0, 7, 0) and Q.LC() == 1

def add(r, s, a=1):
    """r + a*s, with exact cancellation of zero entries."""
    out = r.copy()
    for k, t in s.items():
        val = out.get(k, 0) + a*t
        if val:
            out[k] = val
        else:
            out.pop(k, None)
    return out

def multiple(r, a):
    return {k: a*t for k, t in r.items() if a*t}

def tail(f):
    return [(m, -int(t)) for m, t in f.terms()[1:]]

p_tail, q_tail = tail(P), tail(Q)

@cache
def normal_monomial(k, j, i):
    """Reduce z^k y^j x^i using the monic equations P and Q."""
    if k >= 2:
        base, k = p_tail, k-2
    elif j >= 7:
        base, j = q_tail, j-7
    else:
        return {14*i + 7*k + j: 1}
    r = {}
    for (l, m, n), t in base:
        r = add(r, normal_monomial(k+l, j+m, i+n), t)
    return r

def normal_form(f):
    out = {}
    for m, t in f.terms():
        out = add(out, normal_monomial(*m), int(t))
    return out

def shift(r, n):
    """Multiply by x^n. Negative shifts are allowed in the Laurent ring."""
    return {i+14*n: t for i, t in r.items()}

def rows():
    for f, j, k in product(R[1:], range(7), range(2)):
        r = normal_form(f*poly(y**j*z**k))
        assert r
        for i in range(4):
            yield shift(r, i-min(r)//14)

def bezout(a, b):
    u, v, s, t = 1, 0, 0, 1
    while b:
        q = a // b
        a, b, u, v, s, t = b, a-q*b, s, t, u-q*s, v-q*t
    return a, u, v

def clean(r, basis, top):
    for j in sorted(basis, reverse=True):
        if j < top and j in r:
            h = basis[j][j]
            q = (r[j]+h//2)//h
            if q:
                r = add(r, basis[j], -q)
    return r

def echelon(matrix):
    basis = {}
    for r in sorted(matrix, key=lambda v: (max(v), len(v))):
        while r:
            i = max(r)
            t = r[i]
            if i not in basis:
                basis[i] = clean(r if t > 0 else multiple(r, -1), basis, i)
                break
            s = basis[i]
            h = s[i]
            if t % h == 0:
                r = add(r, s, -(t//h))
            else:
                g, u, v = bezout(t, h)
                assert u*t + v*h == g and g > 0 and t % g == h % g == 0
                basis[i] = clean(add(multiple(r, u), s, v), basis, i)
                r = add(multiple(r, -(h//g)), s, t//g)
    return basis

def check():
    if not __debug__:
        raise RuntimeError("Run without -O, so all assertions are checked.")
    matrix = list(rows())
    basis = echelon(matrix)
    assert (len(matrix), len(basis)) == (280, 246)
    print("280 integer rows, 246 pivots")
    tests = [(c-z)*(c-2*z), x*z-7*z+3*c, y*z-17*z+8*c, z*z-49*z+24*c]
    for j, target in enumerate(tests, 1):
        r = normal_form(poly(y*z*v*target))
        while r:
            i = max(r)
            s = basis[i]
            assert r[i] % s[i] == 0
            r = add(r, s, -(r[i]//s[i]))
        print("Target", j, "reduces to zero.")

if __name__ == "__main__":
    check()
