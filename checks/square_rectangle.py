"""Check all six completions and the local inequality of Theorem 2.3."""
from fractions import Fraction
from itertools import combinations, product


triples = [(17, 31, 25), (439, 527, 485),
           (5209, 16337, 12125), (71, 97, 85)]
for x, y, z in triples:
    assert 0 < x < z < y and x*x + y*y == 2*z*z


def check(first, second):
    q, r = (Fraction(u, first[2]) for u in first[:2])
    s = Fraction(second[1], second[2])
    V = [1, r, s, r*s]
    completions = []
    for v, w in combinations(V, 2):
        v, w = sorted([v, w])
        (x, y, z), = [t for t in triples if t[1] * v == t[2] * w]
        u = v * Fraction(x, z)
        assert w*w + u*u == 2*v*v
        if w == r*v:
            assert u == q*v
        completions.append((v, w, u))

    # Sum over the four translated M events on the left. On the right
    # count the four H events at the completion points and ten errors.
    support = sorted({k*t for edge in completions for t in edge for k in [1, q]})
    markers = [(support.index(v), support.index(q*v)) for v in V]
    other = [(v, w, t) for v, w, t in completions if w != r*v]
    holes = [(support.index(t), support.index(q*t)) for _, _, t in other]
    errors = [tuple(support.index(k*t) for t in edge)
              for k, edges in [(1, completions), (q, other)] for edge in edges]
    assert len(errors) == 10 and len(holes) == 4
    cases = 0
    for f in product([0, 1], repeat=len(support)):
        lhs = sum(f[i]*f[j] for i, j in markers)
        rhs = 1 + sum((1-f[i])*(1-f[j]) for i, j in holes)
        rhs += sum(f[i]*f[j]*f[k] for i, j, k in errors)
        assert lhs <= rhs
        cases += 1
    print(f"Verified 6 pairs and {cases} assignments with horizontal ratio {r}.")


if __name__ == "__main__":
    check(triples[0], triples[1])
    check(triples[1], triples[0])
