"""Verify that a constant additive defect on all square APs is zero."""
from fractions import Fraction
from math import gcd, lcm, isqrt

def add(row, other, scale):
    for i, v in other.items():
        a = row.get(i, 0) + scale*v
        if a:
            row[i] = a
        elif i in row:
            del row[i]

def certificate(bound=1225):
    # A syzygy is a finite list of coefficients whose weighted sum of
    # formal rows [x]+[y]-2[z] vanishes. The sums of the coefficients
    # of our integer syzygies have greatest common divisor one.
    rows = {}
    g = 0
    for y in range(3, bound+1, 2):
        for x in range(1, y, 2):
            s = (x*x+y*y)//2
            z = isqrt(s)
            if z*z != s:
                continue
            row = {x: 1, y: 1, z: -2}
            coeff = {(x,y,z): 1}
            while row:
                p = max(row)
                a = Fraction(row[p])
                if p not in rows:
                    rows[p] = ({u:v/a for u,v in row.items()},
                               {u:v/a for u,v in coeff.items()})
                    break
                pivot, combo = rows[p]
                add(row,pivot,-a)
                add(coeff,combo,-a)
            if row:
                continue
            den = lcm(*(w.denominator for w in coeff.values()))
            sol = {t:int(w*den) for t,w in coeff.items()}
            check = {}
            for (i,j,k), w in sol.items():
                assert 0 < i < k < j <= bound and i*i+j*j == 2*k*k
                add(check, {i:1,j:1,k:-2}, w)
            assert not check
            new_g = gcd(g, sum(sol.values()))
            if g != new_g:
                print("Largest entry", y, "sum", sum(sol.values()), "gcd", new_g)
            g = new_g
            if g == 1:
                return g
    return g

if __name__ == "__main__":
    assert certificate() == 1
