"""Finite checks for the descent in the exact inverse theorem. Standard Python."""
from fractions import Fraction
from math import gcd

START = 40_000

def primes_to(n):
    is_prime = bytearray([1]) * (n+1)
    for p in range(2, n+1):
        if is_prime[p]:
            yield p
            for k in range(p*p, n+1, p):
                is_prime[k] = 0

primes = list(primes_to(START))

def smooth(n, p):
    """Test if every prime factor of n is strictly less than p, for n < p^2."""
    assert 0 < n < p*p and p <= START
    for q in primes:
        if q*q > n:
            return n < p
        while n % q == 0:
            n //= q
    return n < p

def small_cases():
    exceptional = {}
    for p in primes:
        if p <= 17:
            continue
        g = 0
        for t in range(1, p, 2):
            if smooth((p*p+t*t)//2, p):
                g = gcd(g, t)
                if g == 1:
                    break
        if g != 1:
            exceptional[p] = g
    assert exceptional == {29: 3}
    assert 21**2+20**2 == 29**2
    print("Small primes verified. The sole gcd exception is 29, with gcd 3.")

def split(n):
    if gcd(n, 65) != 1:
        return False
    for p in primes:
        if p*p > n:
            break
        if n % p == 0:
            if p % 4 != 1:
                return False
            while n % p == 0:
                n //= p
    return n % 4 == 1

def covering():
    # Check two chains of closed intervals covering a real interval.
    for residue in [1, 2]:
        right = Fraction(START)
        for s in range(1, 17*START//65+1):
            if s % 5 not in (residue, 5-residue) or not split(s):
                continue
            d = 65*s
            if Fraction(40*d, 39) <= right:
                right = max(right, Fraction(8*d, 7))
        assert right >= 17*START
        print("Covered [40000, 680000] for s congruent to ±%d mod 5." % residue)
    for a in (Fraction(7, 8), Fraction(39, 40)):
        assert (1/a + a*Fraction(197, 200)**2)/2 < Fraction(999, 1000)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O, so all assertions are checked.")
    small_cases()
    covering()
