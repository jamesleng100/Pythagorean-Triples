"""Exact certificate for the density bound using four progressions of squares.

Requires only the Python standard library. Each of the two polynomials is
evaluated on every binary input. The expectation comparisons use rational
ratios, including the eight orientations and the symmetries of each shape.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import isqrt
from pathlib import Path

TRIPLES = [(17, 31, 25), (439, 527, 485),
           (5209, 16337, 12125), (71, 97, 85)]
SHAPES = ["abcdefghi", "abdefhijklm"]
POINTS = dict(zip("abcdefghijklm",
                  [(i, j, 0) for j in range(3) for i in range(3)]
                  + [(i, j, 1) for j in range(2) for i in range(2)]))
CORNERS = ["aej", "bfk", "dhl", "eim"]
DATA = Path(__file__).with_name("square_fifths.txt")


def completion(ratio):
    """Return t and row number with (1, ratio, t) proportional to the row."""
    for i, (x, y, z) in enumerate(TRIPLES):
        if ratio == Fraction(y, z):
            return Fraction(x, z), i
        if ratio == Fraction(z, y):
            return Fraction(x, y), i
    raise ValueError(ratio)


def orientations():
    r, s = Fraction(31, 25), Fraction(527, 485)
    for u, v in permutations([r, s]):
        for m, n in product([-1, 1], repeat=2):
            R, S = u**m, v**n
            T, i = completion(R*S)
            assert i in (2, 3)
            yield {x: R**a*S**b*T**c for x, (a, b, c) in POINTS.items()}


def symmetries(h):
    """List eight permutations. Each of the four for shape 1 occurs twice."""
    labels = SHAPES[h]
    inverse = {POINTS[x]: x for x in labels}
    for swap, flip_x, flip_y in product([False, True], repeat=3):
        if h == 1:
            flip_y = flip_x
        perm = {}
        for label in labels:
            x, y, layer = POINTS[label]
            if swap:
                x, y = y, x
            if flip_x:
                x = 2-layer-x
            if flip_y:
                y = 2-layer-y
            perm[label] = inverse[x, y, layer]
        assert set(perm.values()) == set(labels)
        yield perm


PERMS = [list(symmetries(h)) for h in (0, 1)]
ORIENTATIONS = list(orientations())


def laws(h):
    for values in ORIENTATIONS:
        for perm in PERMS[h]:
            yield {x: values[y] for x, y in perm.items()}


def labels(word):
    return "" if word == "_" else word


def ratios(h, word):
    """A monomial has the same expectation after any common dilation."""
    def normalized(values):
        pts = sorted(values[x] for x in labels(word))
        return tuple(t/pts[0] for t in pts)
    return Counter(normalized(values) for values in laws(h))


def mask(h, letters):
    return sum(1 << SHAPES[h].index(c) for c in set(letters))


def monomial(poly, h, word, weight):
    for perm in PERMS[h]:
        bits = mask(h, [perm[c] for c in labels(word)])
        poly[h][bits] += weight


def check_strip(scores):
    """Construct a potential on four middle bits and two outer pairs."""
    edges = []
    for middle, top, bottom in product(range(32), range(8), range(8)):
        def state(j):
            return (((middle >> j) & 15) + 16*((top >> j) & 3)
                    + 64*((bottom >> j) & 3))

        square = top + 8*((middle >> 1) & 7) + 64*bottom
        bad = bin(middle).count("1") < 3
        edges.append((state(0), state(1), scores[square] - 1024*bad))

    # A shortest path calculation suggests a potential. The explicit
    # check below suffices regardless of how the potential was found.
    phi = [0]*256
    for _ in range(256):
        old = phi[:]
        for u, v, cost in edges:
            phi[v] = min(phi[v], phi[u]+cost)
        if old == phi:
            break
    assert len(edges) == 2048
    assert all(cost + phi[u] - phi[v] >= 0 for u, v, cost in edges)
    print("Verified the visit inequality on all 2048 strips.")


def verify_certificate(path, stability=False):
    if not __debug__:
        raise RuntimeError("Assertions are needed for this check.")
    for x, y, z in TRIPLES:
        assert 0 < x < z < y and x*x+y*y == 2*z*z
    assert len(ORIENTATIONS) == 8
    lines = path.read_text(encoding="ascii").splitlines()
    D = int(lines[0])
    assert D > 0
    # Expected sum before the inequalities is 8D(3-5a).
    poly = [Counter(), Counter()]
    monomial(poly, 0, "_", 3*D)
    monomial(poly, 0, "a", -5*D)
    changes = [[], []]
    cost = 0
    equalities = 0
    inequalities = 0
    for line in lines[1:]:
        weight, h, family, op, left, right = line.split()
        weight, h = int(weight), int(h)
        assert h in (0, 1) and weight > 0
        if op == "-":
            k = int(left)
            assert k in (0, 1)
            assert ratios(h, family) == ratios(k, right)
            monomial(poly, h, family, weight)
            monomial(poly, k, right, -weight)
            equalities += 1
            continue

        # For an increasing predicate H use H(E_i E_{di}) - H(1-E_i).
        # All pairs have the same ratio d. The event E_i E_{di} forces
        # the absence of E_{ti} except on an error of probability <= eta.
        assert op == ">" and len(left) == len(right) == len(set(left))
        blocks = family.split("|")
        assert all(blocks) and set("".join(blocks)) == set(left)
        for values in laws(h):
            d, = {values[y]/values[x] for x, y in zip(left, right)}
            completion(d)
        cost += weight*len(left)
        partner = dict(zip(left, right))
        for perm in PERMS[h]:
            test = []
            for block in blocks:
                first = mask(h, [perm[c] for c in block])
                second = mask(h, [perm[partner[c]] for c in block])
                test.append((first, first | second))
            changes[h].append((weight, test))
        inequalities += 1

    # A bad corner of shape 1 is itself a translate of one of the rows.
    for values in ORIENTATIONS:
        for u, v, w in CORNERS:
            assert completion(values[v]/values[u])[0] == values[w]/values[u]
    penalty = 0
    scores = []
    for h in (0, 1):
        corners = [mask(h, t) for t in CORNERS] if h else []
        good = 0
        for bits in range(1 << len(SHAPES[h])):
            score = sum(w for m, w in poly[h].items() if bits & m == m)
            for weight, test in changes[h]:
                forced = any(bits & v == v for _, v in test)
                missing = any(bits & u == 0 for u, _ in test)
                score += weight*(int(forced)-int(missing))
            if h == 0:
                scores.append(score)
            bad = sum(bits & m == m for m in corners)
            if bad:
                penalty = max(penalty, (-score+bad-1)//bad)
            else:
                if h == 1 or not stability:
                    assert score >= 0
                good += 1
        print(f"Shape {h} passed, {good} patterns without bad corners.")
    if stability:
        assert (equalities, inequalities) == (62, 12)
        assert D == 18432 and cost == 127688 and penalty <= 102688
        factor = Fraction(8*cost+4*penalty, 8*D)
        assert factor <= Fraction(22379, 2304)
        assert 8*D == 144*1024
        assert 115*144 == 16560
        assert factor + Fraction(5*138, 16560) <= Fraction(22475, 2304)
        check_strip(scores)
    else:
        assert (equalities, inequalities) == (65, 11)
        assert (D, cost, penalty) == (306320, 1681480, 1448160)
        assert 8*cost+4*penalty <= 8*D*8
    print(f"{equalities} identities, {inequalities} increasing predicates.")
    print(f"Denominator {D}, change cost {cost}, corner penalty {penalty}.")
    print("Coefficient of the largest intersection is at most",
          Fraction(8*cost+4*penalty, 8*D))


def main():
    verify_certificate(DATA)
    verify_certificate(DATA.with_name("square_fifths_stability.txt"), True)

    # A matching example for the four prescribed triples.
    for p in (17, 31, 97, 5209):
        assert all(p % q != 0 for q in range(2, isqrt(p)+1))

    def chi(n):
        y = 0
        for p, w in [(17, 3), (31, 1), (97, 2), (5209, 3)]:
            while n % p == 0:
                n //= p
                y += w
        return y % 5

    rows = [((chi(x)-chi(z)) % 5, (chi(y)-chi(z)) % 5)
            for x, y, z in TRIPLES]
    assert rows == [(3, 1), (3, 2), (1, 3), (2, 4)]
    for triple in TRIPLES:
        assert all(any((k+chi(x)) % 5 >= 3 for x in triple) for k in range(5))
    print("All four families avoided in the cyclic example at density 3/5.")


if __name__ == "__main__":
    main()
