"""Finite local tests of the extra residue classes in Proposition 11.1.

All calculations are over the rationals.  Use primes at most 1500 and
target valuations 2, 4, 6.  These tests do not verify the sieve.
"""
from fractions import Fraction
from math import isqrt


def valuation(x, p):
    x = Fraction(x)
    if x == 0:
        raise ValueError("unexpected zero in a valuation")
    a, b = x.numerator, x.denominator
    e = 0
    while a % p == 0:
        a //= p
        e += 1
    while b % p == 0:
        b //= p
        e -= 1
    return e


def lift(f, derivative, z, p, exponent):
    # Newton lifting with a unit derivative and integral coefficients.
    assert f(z) % p == 0
    modulus = p ** exponent
    while f(z) % modulus:
        z = (z - f(z) * pow(derivative(z), -1, modulus)) % modulus
    return z


def values(p, m, n):
    assert valuation(m, p) == 0 and valuation(n, p) == 0
    a, b, c = m*m + 2*m*n - n*n, m*m - 2*m*n - n*n, m*m + n*n
    assert a*a + b*b == 2*c*c and min(a, b, c) != 0
    return tuple(valuation(x, p) for x in (a, b, c))


def quartic(p, c, r, s, t, scale):
    c, r = map(Fraction, (c, r))
    a = 3 + c*c + 2/(c*c)
    h = a + 1
    b = (1 + h - 2*r*r - h/(2*r*r))/4
    u, v = s*s-b*t*t, s*t
    return values(p, (u*u+a*v*v)/scale, (2*u*v)/scale)


def check_seven(p, e):
    k = 12 + 2*e
    c = lift(lambda x: x**4-2, lambda x: 4*x**3,
             next(x for x in range(p) if (x**4-2) % p == 0), p, k)
    r = lift(lambda x: 2*x*x-1, lambda x: 4*x,
             pow(c*c, -1, p), p, k)
    for sign, target in ((-1, (2*e, 0, 0)), (1, (0, 2*e, 0))):
        root = sign*(1+c*c)
        assert quartic(p, c, r, root+p**e, 1, 1) == target


def check_five(p, e):
    k = 12 + 2*e
    i = lift(lambda x: x*x+1, lambda x: 2*x,
             next(x for x in range(p) if (x*x+1) % p == 0), p, k)
    c0 = lift(lambda x: x**4+(4*p**4-4)*x*x+2*p**8,
              lambda x: 4*x**3+2*(4*p**4-4)*x, 2, p, k)
    r = Fraction(1, p)
    beta = i*(1-2*r*r)
    t = p*p
    s = (beta/2+p**(e-1))*t
    assert quartic(p, Fraction(c0, p*p), r, s, t, p*p) == (0, 0, 2*e)
    r = p**(e+1)
    x = Fraction(i, 2)+p**e
    assert values(p, x*x+Fraction(2*r*r-1, 4), x) == (0, 0, 2*e)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    count = 0
    for p in range(5, 1501, 2):
        if p % 8 not in (5, 7) or any(p % d == 0 for d in range(2, isqrt(p)+1)):
            continue
        for exponent in (1, 2, 3):
            (check_five if p % 8 == 5 else check_seven)(p, exponent)
        count += 1
    print(f"Checked the extra local prescriptions at {count} primes.")
