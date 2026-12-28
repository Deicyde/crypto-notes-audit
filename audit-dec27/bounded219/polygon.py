"""Exact finite checks for stacked boxes in Note 219. Run with Python 3.10+."""
from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def rank(rows):
    """Fraction-free elimination. Rows may have arbitrary common scale."""
    pivots = {}
    for v in rows:
        for j in range(len(v)):
            c = v[j]
            if not c:
                continue
            if j not in pivots:
                pivots[j] = v
                break
            a = pivots[j]
            v = tuple(a[j]*x - c*y for x, y in zip(v, a))
    return len(pivots)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def dot(row, z):
    return sum(a*b for a, b in zip(row, z))


def verify(p):
    d = 2*p + 2
    # h(z) >= 0, with the constant first. Every point has homogeneous
    # coordinates (40, 40u, 40v, ...). Intersect the polygon lines first.
    base = [(0, 1, 0), (0, 0, 1), (1, -1, 0), (1, 0, -1),
            (-1, 4, 2), (-1, 2, 4), (-3, 8, 8)]
    corners = set()
    for (a,b,c), (f,g,h) in combinations(base, 2):
        det = b*h-c*g
        if det:
            u, v = 40*(c*f-a*h), 40*(a*g-b*f)
            if all((40*det*x + u*y + v*z)*det >= 0 for x,y,z in base):
                assert u % det == v % det == 0
                corners.add((u//det, v//det))
    levels = {(5,10):1, (10,5):1, (0,20):2, (20,0):2,
              (0,40):3, (40,0):3, (40,40):4}
    assert corners == levels.keys()
    old = [row + (0,)*(2*p) for row in base]
    central = old.pop()
    for j in range(2*p):
        s = 1 if j < p else -1
        for sign in (-1, 1):
            old.append((1,s,-s) + tuple(-sign*int(i == j) for i in range(2*p)))
    # An extreme point has each coordinate at a box endpoint. For fixed
    # signs this is affine over the polygon, so only corners can be extreme.
    R = (40,7,7) + (0,)*(2*p)
    signs = list(product((-1,1), repeat=2*p))
    points = [R]
    for u,v in sorted(corners):
        points.extend(sorted({(40,u,v) + tuple(z*(40+u-v if j<p else 40-u+v)
                              for j,z in enumerate(s)) for s in signs}))
    N = len(points)
    assert N == len(set(points)) == 1 + 5*4**p + 2**(p+1)
    assert dot(central,R) < 0 and all(dot(a,R) > 0 for a in old)
    assert all(dot(central,z) >= 0 for z in points[1:])
    assert rank(points[1:]) == d+1

    # Stack over the unique visible facet. Each ridge supplies one new
    # supporting row vanishing at R, with all other old vertices above it.
    face = [z for z in points[1:] if not dot(central,z)]
    assert rank(face) == d
    ridges = [i for i,a in enumerate(old) if rank(z for z in face if not dot(a,z)) == d-1]
    assert ridges == list(range(4,len(old)))
    rows = old.copy()
    stacked = {}
    for i in ridges:
        stacked[i] = len(rows)
        rows.append(tuple(dot(old[i],R)*x - dot(central,R)*y for x,y in zip(central,old[i])))
    assert len(rows) == 4*d
    facets = []
    for a in rows:
        slack = [dot(a,z) for z in points]
        assert min(slack) == 0
        facet = frozenset(i for i,s in enumerate(slack) if not s)
        assert rank(points[i] for i in facet) == d
        facets.append(facet)
    assert len(set(facets)) == len(rows)
    active = [sum(1<<j for j,F in enumerate(facets) if i in F) for i in range(N)]

    def normals(mask):
        return rank(rows[j][1:] for j in bits(mask))

    assert all(normals(t) == d for t in active)
    adj = [0]*N
    for i,j in combinations(range(N), 2):
        common = active[i] & active[j]
        if common.bit_count() >= d-1 and normals(common) == d-1:
            adj[i] |= 1<<j
            adj[j] |= 1<<i

    def walk(start, allowed):
        dist, todo = {start:0}, [start]
        unseen = allowed ^ (1<<start)
        for i in todo:
            new = adj[i] & unseen
            unseen ^= new
            for j in bits(new):
                dist[j] = dist[i]+1
                todo.append(j)
        return dist

    all_vertices = (1<<N)-1
    distance = walk(0,all_vertices)
    assert len(distance) == N and distance[0] == 0
    assert all(distance[i] == levels[points[i][1:3]] for i in range(1,N))
    assert set(bits(adj[0])) == {i for i,z in enumerate(points) if z in face}
    diameter = max(max(walk(i,all_vertices).values()) for i in range(N))

    # A label fixes one sign per box coordinate. All such labels are
    # unavoidable at levels 2 and 4 because those vertices are simple.
    def pattern(s):
        return sum(1 << (6+2*j+int(z>0)) for j,z in enumerate(s))

    required = {pattern(s):s for s in signs}
    box = sum(1<<j for j in range(6,len(old)))
    for level, multiplicity in [(2,2),(4,1)]:
        masks = [active[i] for i in range(N) if distance[i] == level]
        assert all(t.bit_count() == d for t in masks)
        assert Counter(t & box for t in masks) == Counter({m:multiplicity for m in required})

    # At level 3 the maximum coverage is measured over *every* basis.
    # A full basis containing both signs twice would have dependent rows.
    middle = [i for i in range(N) if distance[i] == 3]
    selected = [set() for _ in points]
    max_cover = 0
    for i in middle:
        A = points[i][1:3] == (0,40)
        owner = 0 if A else 1
        doubled = 6 if A else 6+2*p
        for b in combinations(bits(active[i]), d):
            mask = sum(1<<j for j in b)
            if normals(mask) != d:
                continue
            count = sum(m & mask == m for m in required)
            max_cover = max(max_cover,count)
        for m,s in required.items():
            if (s[1] == s[p+1]) == A and m & active[i] == m:
                b = m | (3 << doubled) | (1 << owner)
                assert b.bit_count() == d and normals(b) == d and b & active[i] == b
                selected[i].add(b)
    assert max_cover == 2 and len(required) == max_cover*len(middle)*2**(p-2)
    assert all(len(selected[i]) == 2**(p-2) for i in middle)
    for m in required:
        assert sum(m & b == m for i in middle for b in selected[i]) == 1

    # Select one basis at every other vertex. At a first-level vertex
    # keep the old rows and the stacked row of the incident sloping edge.
    apex = 0
    for j in bits(active[0]):
        if normals(apex | (1<<j)) > apex.bit_count():
            apex |= 1<<j
    selected[0].add(apex)
    for i in range(1,N):
        if distance[i] == 1:
            t = active[i] & ((1<<len(old))-1)
            assert (t & 48).bit_count() == 1
            j = 4 if t & (1<<4) else 5
            selected[i].add(t | (1<<stacked[j]))
        elif distance[i] != 3:
            selected[i].add(active[i])

    # A label's support is a bit set of vertices. Connectivity in the
    # original graph guarantees consecutive layers for any starting vertex.
    support = {}
    for i, bases in enumerate(selected):
        for b in bases:
            assert b.bit_count() == d and normals(b) == d and b & active[i] == b
            label = b
            while True:
                support[label] = support.get(label,0) | (1<<i)
                if not label:
                    break
                label = (label-1) & b
    assert all(t.bit_count() == 1 for m,t in support.items() if m.bit_count() == d)
    for t in set(support.values()):
        if t.bit_count() > 1:
            assert len(walk(next(bits(t)),t)) == t.bit_count()
    print(f'p={p} d={d} facets={len(rows)} vertices={N} edges={sum(a.bit_count() for a in adj)//2} '
          f'levels={[distance_count for _,distance_count in sorted(Counter(distance.values()).items())]} '
          f'diameter={diameter} labels_forced={len(required)} max_per_basis={max_cover} '
          f'bases_per_middle={2**(p-2)} connected_labels={len(support)}')


if __name__ == '__main__':
    for p in (2,3,4):
        verify(p)
