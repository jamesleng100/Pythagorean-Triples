"""Verify two finite identities for triples of squares in progression.

No dependencies outside the Python standard library. Integer verification at
the end is independent of how the candidate identities were discovered.
"""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

def triples(limit):
    triples = []
    for m in range(2, isqrt(limit) + 1):
        for n in range(1, m):
            if (m+n) % 2 == 0 or gcd(m,n) != 1:
                continue
            x = abs(m*m - 2*m*n - n*n)
            y = m*m + 2*m*n - n*n
            z = m*m + n*n
            for k in range(1, limit//z + 1, 2):
                triples.append((k*x,k*y,k*z))
    return sorted(triples, key=lambda t:t[2])

def add(row, other, scale):
    for j, value in other.items():
        x = row.get(j,0) + value*scale
        if x:
            row[j] = x
        else:
            row.pop(j,None)

def find(limit, centers):
    # For each z, eliminate the differences [x]+[y]-[u]-[v] between
    # two endpoint pairs with common center z. Track integer witnesses
    # after clearing denominators.
    basis = {}
    first = {}
    def reduce(row, coeff, insert):
        while row:
            j = max(row)
            w = Fraction(row[j])
            if j not in basis:
                if insert:
                    basis[j] = ({u:v/w for u,v in row.items()},
                                {u:v/w for u,v in coeff.items()})
                return False
            pivot, recorded = basis[j]
            add(row, pivot, -w)
            add(coeff, recorded, -w)
        return True
    for triple in triples(limit):
        x,y,z = triple
        if z not in first:
            first[z] = triple
            continue
        u,v,_ = first[z]
        assert len({x,y,u,v}) == 4
        reduce({x:1,y:1,u:-1,v:-1}, {triple:1,first[z]:-1}, True)
    for t in centers:
        a,b,_ = first[t]
        coeff = {first[t]:1}
        if not reduce({a:1,b:1,t:-2}, coeff, False):
            raise ValueError("No witness")
        den = 1
        for value in coeff.values():
            den *= value.denominator // gcd(den, value.denominator)
        yield t,den,{key:int(v*den) for key,v in coeff.items()}

def verify(t,d,coeff):
    assert d > 0 and type(d) is int
    endpoints, centers = Counter(), Counter()
    for (x,y,z),w in coeff.items():
        assert type(w) is int
        assert 0 < x < z < y and x*x + y*y == 2*z*z
        endpoints[x] += w
        endpoints[y] += w
        centers[z] += w
    assert all(w == (2*d if p == t else 0) for p,w in endpoints.items())
    assert all(w == (d if p == t else 0) for p,w in centers.items())
    assert endpoints[t] == 2*d and centers[t] == d

if __name__ == "__main__":
    ds = []
    for t,d,coeff in find(5000,[41,281]):
        verify(t,d,coeff)
        ds.append(d)
        print(f"Center {t}, multiplier {d}, {len(coeff)} nonzero coefficients")
    assert gcd(*ds) == 1
