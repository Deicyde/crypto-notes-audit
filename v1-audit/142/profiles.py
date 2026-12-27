"""Finite checks on two standard PL 4-spheres. Run with python3 profiles.py."""

from collections import Counter
from itertools import combinations, product
from math import comb, prod


def faces(facets, size):
    return {s for f in facets for s in combinations(f, size)}


def profile(facets):
    assert all(len(f) == 5 and tuple(sorted(set(f))) == f for f in facets)
    walls = Counter(s for f in facets for s in combinations(f, 4))
    assert set(walls.values()) == {2}
    return tuple(len(faces(facets, r)) for r in range(1, 6))


def subdivide(facets, rank):
    face = min(facets)[:rank]
    star = {f for f in facets if set(face).issubset(f)}
    assert len(star) == {4: 2, 5: 1}[rank]
    new = max(max(f) for f in facets) + 1
    cones = {tuple(x for x in f if x != v) + (new,) for v in face for f in star}
    result = (facets - star) | cones
    before, after = profile(facets), profile(result)
    assert (after[0]-before[0], after[1]-before[1]) == (1, 10-rank)
    return result


def counts(facets):
    # Edges point from a larger face to an included smaller one.
    vertices = [s for i in range(1, 6) for s in sorted(faces(facets, i))]
    ids = {s: i for i, s in enumerate(vertices)}
    down = [{ids[t] for i in range(1, len(s)) for t in combinations(s, i)}
            for s in vertices]
    histogram = Counter()

    def visit(candidates, colors):
        for v in candidates:
            ranks = (len(vertices[v]),) + colors
            histogram[ranks] += 1
            visit(candidates & down[v], ranks)

    visit(set(ids.values()), ())
    return len(vertices), sum(map(len, down)), histogram


def normalize(name, facets, h):
    original = profile(facets)
    v, e = original[:2]
    steps = (h - (6*v - e), h - (e - 5*v))
    assert min(steps) >= 0
    for rank, repeat in zip((5, 4), steps):
        for _ in range(repeat):
            facets = subdivide(facets, rank)
    target = (2*h, 11*h, 24*h + 20, 25*h + 30, 10*h + 12)
    assert profile(facets) == target
    order, edges, actual = counts(facets)
    expected = {r: target[r[-1]-1] * prod(comb(j, i) for i, j in zip(r, r[1:]))
                for k in range(1, 6) for r in combinations(range(1, 6), k)}
    assert actual == expected and len(actual) == 31
    assert (order, edges) == (72*h + 62, 816*h + 900)
    print(f'{name}: {original}, facet/tetrahedron steps {steps} -> {target}')
    return order, edges, actual


if __name__ == '__main__':
    simplex = set(combinations(range(6), 5))
    cross = set(product(*(range(2*i, 2*i + 2) for i in range(5))))
    for h in (21, 27):
        print(f'h = {h}')
        a = normalize('5-simplex boundary', simplex, h)
        b = normalize('5-cross-polytope boundary', cross, h)
        assert a == b
        n, m, hist = a
        print(f'graphs: {n} vertices, {m} edges, {sum(hist.values())} nonempty cliques')
        print('all 31 color-subset counts agree with each other and the formula')
