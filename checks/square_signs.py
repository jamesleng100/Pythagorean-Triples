"""A finite certificate for multiplicative sign colourings of square APs."""
from math import prod

TRIPLES = [
    (1, 7, 5), (7, 23, 17), (17, 31, 25), (1, 41, 29), (31, 49, 41),
    (17, 73, 53), (49, 71, 61), (23, 89, 65), (47, 79, 65), (7, 103, 73),
    (71, 97, 85), (41, 113, 85), (41, 119, 89), (7, 137, 97),
    (31, 151, 109), (97, 127, 113), (73, 161, 125), (127, 161, 145),
    (47, 217, 157), (23, 289, 205), (151, 343, 265), (329, 697, 545),
    (161, 961, 689), (713, 959, 845), (329, 1649, 1189), (529, 2009, 1469),
    (679, 2047, 1525), (511, 2449, 1769), (1649, 2369, 2041),
    (791, 3337, 2425), (1127, 3239, 2425), (1921, 4753, 3625),
    (1057, 5207, 3757), (3689, 4223, 3965), (119, 6319, 4469),
    (1207, 6601, 4745), (3193, 6601, 5185), (5311, 6223, 5785),
]

def factor(n):
    p = 2
    while n > 1:
        while n % p == 0:
            yield p
            n //= p
        p += 1

def verify():
    assert all(0 < x < z < y and x*x + y*y == 2*z*z for x,y,z in TRIPLES)
    primes = sorted({p for triple in TRIPLES for n in triple for p in factor(n)})
    tests = [[] for p in primes]
    signs = {}
    for triple in TRIPLES:
        factors = [list(factor(n)) for n in triple]
        tests[primes.index(max(sum(factors, [])))].append(factors)

    def search(i):
        if i == len(primes):
            raise AssertionError("Found an avoiding assignment")
        count = 0
        for sign in (1, -1):
            signs[primes[i]] = sign
            for factors in tests[i]:
                colours = [prod(signs[p] for p in fs) for fs in factors]
                if colours[0] == colours[1] == colours[2]:
                    count += 2 ** (len(primes) - i - 1)
                    break
            else:
                count += search(i+1)
        return count

    assert search(0) == 2**len(primes)
    print(f"Certified {len(TRIPLES)} triples on {len(primes)} primes.")

if __name__ == "__main__":
    verify()
