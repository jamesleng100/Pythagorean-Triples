"""Check the prime descent construction by integer arithmetic. Python 3."""
from math import gcd, isqrt

def primes(n):
    flags = bytearray([1])*(n+1)
    for p in range(2, n+1):
        if flags[p]:
            yield p
            flags[p*p::p] = bytes(max(0, (n-p*p)//p+1))

def make_triple(p):
    """Choose R=a^2+b^2 slightly smaller than 2p and solve m^2=-p^2 mod R."""
    a = isqrt(2*p-2)
    a -= (a+1) % 2
    b = isqrt(2*p-1-a*a)
    b -= (b+1) % 2
    while b>0 and gcd(a,b)>1:
        b -= 2
    assert b>0
    R = a*a+b*b
    m = a*pow(b,-1,R)*p % R
    m = min(m, R-m)
    assert (p*p+m*m) % R == 0
    return (m,R,(p*p+m*m)//R)

def check(n=10**6):
    exceptions = []
    for p in primes(n):
        if p==2:
            continue
        m,R,s = make_triple(p)
        if not (R>p and s<p):
            exceptions.append((p,m,R,s))
            continue
        assert 0<m<p and m%2==1
        assert R%2==0 and R<2*p and m+p<2*p
        x,y,z = 2*p*m,(p-m)*(p+m),R*s
        assert x*x+y*y == z*z
        assert x%p==0 and x%(p*p)!=0 and y*z%p!=0
    print("Tested odd primes up to",n)
    assert [t[0] for t in exceptions] == [p for p in (3, 5, 11, 13) if p <= n]
    print("Small primes omitted by this construction", exceptions)

    # Check the large-prime step in the second leg. The smallest
    # admissible parameter bound N is (p+3)//2.
    for p in primes(n):
        if p <= 5:
            continue
        limit = (p + 3) // 2
        d = 1 if (p*p+1) % 5 == 0 else 3
        m, k = (p+d)//2, (p-d)//2
        assert 1 <= k < m <= limit and m*m-k*k == p*d
        z = m*m + k*k
        assert z % 5 == 0 and 2*(z//5) <= limit**2

    # Verify that the two signed shear errors cancel exactly in the
    # prime-corner example on all parameter pairs in several boxes.
    ps = set(primes(2*250**2))
    corners = []
    for limit in range(5, 251):
        p = 2*limit - 1
        z = limit**2 + (limit-1)**2
        if p not in ps or z not in ps:
            continue
        corners.append(limit)
        for m in range(2, limit+1):
            for k in range(1, m):
                x, y, w = 2*m*k, m*m-k*k, m*m+k*k
                assert x % p != 0 and x % z != 0
                assert (y % p == 0) == (w % z == 0) == (m == limit and k == m-1)
    assert corners
    print("Boxes with both corner numbers prime through 250", corners)

if __name__ == "__main__":
    check()
