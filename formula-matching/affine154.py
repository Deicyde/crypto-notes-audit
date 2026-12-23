"""Finite checks of orbit averaging, cardinality padding, and the endpoint."""
from fractions import Fraction as F
from itertools import combinations


def perfect(vertices):
    if not vertices:
        yield ()
        return
    a, *others = vertices
    for i, b in enumerate(others):
        for rest in perfect(others[:i]+others[i+1:]):
            yield ((a, b),) + rest


def crossings(u, matching):
    return sum((a in u) != (b in u) for a,b in matching)


def orbit(n):
    l = n//2 - (n//2+1)%2
    t = F(l-1, l+1)
    matchings = list(perfect(list(range(n))))
    sums, counts = {}, {}
    for row in combinations(range(n), l):
        u = set(row)
        seed = sum(1 << i for i in row)
        # Row-specific coefficients, with no symmetry imposed on the initial table.
        b = {(a, b): ((a+3)*(b+5)+seed*(1+a*b))%29-14
             for a,b in combinations(range(n), 2)}
        for matching in matchings:
            c = crossings(u, matching)
            value = seed%19 + sum(b[e] for e in matching)
            sums[c] = sums.get(c, 0) + value
            counts[c] = counts.get(c, 0) + 1
            # Check the edge-indexed diagonal factorization at the endpoint.
            assert abs((l-1)*c - (l+1)*(c-1)) <= l-1
    assert set(counts) == set(range(1, l+1, 2))
    mean = {c:F(sums[c], counts[c]) for c in sums}
    slope = (mean[l]-mean[1])/(l-1)
    assert all(mean[c] == mean[1]+(c-1)*slope for c in mean)
    assert t == 1-2/F(l+1)
    print(f"n={n}, ell={l}, orbit counts={sorted(counts.items())}, affine means={sorted(mean.items())}")


def padding():
    cases = 0
    for n in range(6, 30, 2):
        l = n//2 - (n//2+1)%2
        for child in range(2, n//2+1, 2):
            pad = list(zip(range(child,n,2), range(child+1,n,2)))
            for u in range(1, child, 2):
                extra = (l-u)//2
                assert 0 <= extra <= len(pad)
                big = set(range(u)) | {i for e in pad[:extra] for i in e}
                assert len(big) == l and crossings(big, pad) == 0
                cases += 1
    print(f"{cases} padding sizes passed")


def endpoint():
    tests = 0
    for n in range(6, 260, 2):
        l = n//2 - (n//2+1)%2
        t = F(l-1,l+1)
        assert max(abs(t*c-(c-1)) for c in range(1,l+1,2)) == t
        for j in range(13):
            error = t*j/12
            # Worst possible intercept on the rectangle of endpoint constraints.
            intercept = max((l*y1-yl)/(l-1) for y1 in [F(0),error]
                            for yl in [l-1-error,l-1+error])
            assert intercept == -1+error/t
            tests += 1
    print(f"{tests} exact endpoint and sharp intercept cases passed")


if __name__ == "__main__":
    for n in [6, 8, 10]:
        orbit(n)
    padding()
    endpoint()
