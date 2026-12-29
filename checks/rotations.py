"""Exact consistency checks for the rotation argument. Requires only Python 3."""
from fractions import Fraction as Q
from collections import Counter

CYCLE = [(15, 20, 25), (20, 48, 52), (48, 36, 60), (36, 15, 39)]
DEN = 46800


def multiply(p, q):
    terms = Counter()
    for i, a in p.items():
        for j, b in q.items():
            terms[i + j] += a * b
    return {i: a for i, a in terms.items() if a}


def product(increments):
    pol = {0: 1}
    for inc in increments:
        deg = DEN * inc
        assert deg.denominator == 1
        pol = multiply(pol, {int(deg): 1, -int(deg): -1})
    return pol


def check_rotation(a, b, c):
    a, b, c = map(Q, (a, b, c))
    assert a ** 2 + b ** 2 == c ** 2
    d, s = 1 / c, (a + c) / b
    h, h1 = a / (b * c), b / (a * c)
    # The identities are binary quadratic forms. Test a univariate
    # specialization at three points, with the second variable equal to 1.
    for m in (-1, 0, 1):
        l1 = m + s * d
        l2 = s * m - d
        w = 2 * d * (1 + s ** 2)
        assert 2 * l1 * l2 / w == ((m + h) ** 2 - b ** -2) * b / 2
        assert (l2 ** 2 - l1 ** 2) / w == ((m - h1) ** 2 - a ** -2) * a / 2
        assert (l1 ** 2 + l2 ** 2) / w == (m ** 2 + d ** 2) / (2 * d)
    return h, h1


def check():
    assert all(t[1] == u[0] for t, u in zip(CYCLE, CYCLE[1:] + CYCLE[:1]))
    left, right = zip(*(check_rotation(*t) for t in CYCLE))
    assert (sum(left), sum(right)) == (Q(5699, DEN), Q(5741, DEN))
    difference = Counter(product(left))
    difference.subtract(product(right))
    p = {k: v for k, v in difference.items() if v}
    assert (min(p), max(p)) == (-5741, 5741)
    assert p[min(p)] == p[max(p)] == -1
    assert Q(DEN, 15) == 3120
    # The finite-label argument uses a strict ordering of the other
    # three positions in every pair of reflected decompositions.
    delta = (10, 10, 11, 11)
    H = [int(DEN * h) for h in left]
    H1 = [int(DEN * h) for h in right]
    offsets = [0]
    for h, h1, d in zip(H, H1, delta):
        offsets.append(offsets[-1] + h - h1 + d)
    assert offsets[-1] == offsets[0]
    bound = max(2 * max(H1), 2 * max(H) + max(delta)) + 1
    for i, (h, h1, d) in enumerate(zip(H, H1, delta)):
        t = offsets[i] - h1
        levels = (t + h - offsets[i+1], t - h1 - offsets[i],
                  t - h - offsets[i+1])
        assert levels == (-d, -2*h1, -d-2*h)
        assert all(-bound < v < 0 for v in levels)
    h, h1 = check_rotation(3, 4, 5)
    assert (h, h1) == (Q(3, 20), Q(4, 15))
    assert [12 * Q(5, c) for c in (5, 4, 3)] == [12, 15, 20]
    print("Four rotations and reflections verified")
    print("Laurent terms", len(p), "span", max(p) - min(p))
    print("Offsets", offsets[:-1], "initial depth", bound)
    print("Polynomial degree bound", (max(p) - min(p)) * (12 + 15 + 20))


if __name__ == "__main__":
    check()

