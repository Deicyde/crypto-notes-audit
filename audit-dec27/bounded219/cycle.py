"""Six-dimensional stacked examples with two m-gons. Python 3.10+."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path

helpers = run_path(str(Path(__file__).with_name("polygon.py")))
bits, dot, rank = (helpers[k] for k in ("bits", "dot", "rank"))


def polygon(m):
    # An integer convex polygon in cyclic order on the parabola y=x²-2.
    # Each inward row (c,a,b) means c + ax + by >= 0.
    vertices = [(x,x*x-2) for x in range(1-m,m,2)]
    sides = []
    for i,(x,y) in enumerate(vertices):
        u,v = vertices[(i+1)%m]
        dx,dy = u-x,v-y
        row = (dy*x-dx*y,-dy,dx)
        slack = [dot(row,(1,s,t)) for s,t in vertices]
        assert row[0] > 0 and min(slack) == 0
        assert {j for j,g in enumerate(slack) if not g} == {i,(i+1)%m}
        sides.append(row)
    return vertices, sides


def verify(m):
    assert m >= 4 and m%4 == 0
    vertices, sides = polygon(m)
    old = [(c,a,b,0,0,0,0) for c,a,b in
           [(0,1,0),(0,0,1),(1,-1,0),(1,0,-1),(-1,4,2),(-1,2,4)]]
    central = (-3,8,8,0,0,0,0)
    old += [(c,c,-c,a,b,0,0) for c,a,b in sides]
    old += [(c,-c,c,0,0,a,b) for c,a,b in sides]
    R = (40,7,7,0,0,0,0)
    assert dot(central,R) < 0 and all(dot(row,R) > 0 for row in old)

    # Same base polygon as in polygon.py. With fixed fibre vertices
    # the point depends affinely on (u,v). At scale zero the fibre is a point.
    points = [R]
    names = [(0,None,None)]
    levels = {(5,10):1, (10,5):1, (0,20):2, (20,0):2,
              (0,40):3, (40,0):3, (40,40):4}

    def fibre(scale):
        if not scale:
            yield None,0,0
        else:
            for i,(x,y) in enumerate(vertices):
                yield i,scale*x,scale*y

    for (u,v),level in levels.items():
        for x,a,b in fibre(40+u-v):
            for y,c,d in fibre(40-u+v):
                points.append((40,u,v,a,b,c,d))
                names.append((level,x,y))
    N = len(points)
    assert N == len(set(points)) == 1+5*m*m+2*m
    assert rank(points[1:]) == 7 and all(dot(central,z) >= 0 for z in points[1:])
    face = [z for z in points[1:] if not dot(central,z)]
    assert rank(face) == 6
    ridges = [i for i,row in enumerate(old) if rank(z for z in face if not dot(row,z)) == 5]
    assert ridges == list(range(4,len(old)))
    rows = old.copy()
    stacked = {}
    for i in ridges:
        stacked[i] = len(rows)
        rows.append(tuple(dot(old[i],R)*a - dot(central,R)*b for a,b in zip(central,old[i])))

    active = [0]*N
    facets = set()
    for j,row in enumerate(rows):
        slack = [dot(row,z) for z in points]
        assert min(slack) == 0
        facet = tuple(i for i,value in enumerate(slack) if not value)
        assert rank(points[i] for i in facet) == 6
        facets.add(facet)
        for i in facet:
            active[i] |= 1<<j
    assert len(facets) == len(rows) == 4*m+8

    def normals(mask):
        return rank(rows[j][1:] for j in bits(mask))

    # Classify every pair using the rank of all common active rows.
    assert all(normals(t) == 6 for t in active)
    adj = [0]*N
    for i,j in combinations(range(N),2):
        common = active[i] & active[j]
        if common.bit_count() >= 5 and normals(common) == 5:
            adj[i] |= 1<<j
            adj[j] |= 1<<i

    def walk(start, allowed):
        todo,dist = [start],{start:0}
        unseen = allowed ^ (1<<start)
        for i in todo:
            new = adj[i] & unseen
            unseen ^= new
            for j in bits(new):
                dist[j] = dist[i]+1
                todo.append(j)
        return dist

    distance = walk(0,(1<<N)-1)
    assert distance == {i:name[0] for i,name in enumerate(names)}

    # A vertex of a fibre uses its two incident sides. All collapsed
    # fibre normals span only three dimensions, so every basis takes at
    # most three. Test every triple for the maximum number of vertex pairs.
    incident = [(1<<((i-1)%m)) | (1<<i) for i in range(m)]
    X, Y = [[b<<offset for b in incident] for offset in (6,6+m)]
    for offset in (6,6+m):
        assert normals(((1<<m)-1)<<offset) == 3
    cap = max(sum(b & t == b for b in incident)
              for t in (sum(1<<j for j in triple) for triple in combinations(range(m),3)))
    assert cap == 2
    required = {x|y for x in X for y in Y}
    assert len(required) == m*m
    box = ((1<<(2*m))-1)<<6
    for level,mult in [(2,2),(4,1)]:
        masks = [active[i] for i in range(N) if distance[i] == level]
        assert all(t.bit_count() == 6 for t in masks)
        assert Counter(t & box for t in masks) == Counter({k:mult for k in required})

    # Check the square of tags left after deleting the starting index
    # and its two neighbours from each cycle. Test both exposed ends,
    # every choice of their indices, and every other vertex as well.
    carriers = {tag:{i for i,t in enumerate(active) if t & tag == tag} for tag in required}
    exposed = 0
    diametral = 0
    other = 0
    for start,(level,a,b) in enumerate(names):
        dist = walk(start,(1<<N)-1)
        assert len(dist) == N and max(dist.values()) <= 5
        if level != 1:
            if level == 2:
                other += sum(d == 5 for d in dist.values())
            assert all(d < 5 or {level,names[i][0]} in ({1,4},{2,3}) for i,d in dist.items())
            continue
        exposed += 1
        far_x = {i for i in range(m) if (i-a)%m not in (0,1,m-1)}
        far_y = {i for i in range(m) if (i-b)%m not in (0,1,m-1)}
        assert len(far_x) == len(far_y) == m-3
        far = {(x,y) for x in far_x for y in far_y}
        assert {(names[i][1],names[i][2]) for i,d in dist.items() if d == 5} >= far
        assert all(d < 5 or names[i][0] == 4 for i,d in dist.items())
        assert sum(d == 5 for d in dist.values()) == (m-3)*(m-1)
        diametral += sum(d == 5 for d in dist.values())
        for x,y in far:
            c = carriers[X[x]|Y[y]]
            assert sorted(dist[i] for i in c if names[i][0] in (2,4)) == [3,3,5]
            assert {names[i] for i in c if dist[i] == 4} == {(3,None,y),(3,x,None)}
    assert exposed == 2*m*m and diametral == exposed*(m-3)*(m-1)
    assert other == 2*m*m*max(0,m-7)
    assert (m-3)**2 > 2*(m-3)*cap*(m//4-1)

    # At A_y pair consecutive x's in y's half. At B_x pair consecutive
    # y's in the other half. The unions include exactly three collapsed sides.
    bases = [[] for _ in points]
    covered = Counter()
    for i,(level,x,y) in enumerate(names):
        if level == 0:
            b = 0
            for j in bits(active[i]):
                if normals(b | (1<<j)) > b.bit_count():
                    b |= 1<<j
            bases[i].append(b)
        elif level == 1:
            t = active[i] & ((1<<len(old))-1)
            slope, = (j for j in (4,5) if t & (1<<j))
            bases[i].append(t | (1<<stacked[slope]))
        elif level in (2,4):
            bases[i].append(active[i])
        else:
            assert (x is None) != (y is None)
            if x is None:
                start = 0 if y < m//2 else m//2
                fixed, collapsed = 1 | Y[y], X
            else:
                start = m//2 if x < m//2 else 0
                fixed, collapsed = 2 | X[x], Y
            for j in range(start,start+m//2,2):
                b = fixed | collapsed[j] | collapsed[j+1]
                bases[i].append(b)
                covered.update(k for k in required if k & b == k)
            assert len(set(bases[i])) == m//4
    assert covered == Counter({k:1 for k in required})
    assert len(required) == cap*(2*m)*(m//4)

    support = {}
    for i,family in enumerate(bases):
        assert len(family) == (m//4 if distance[i] == 3 else 1)
        for b in family:
            assert b.bit_count() == normals(b) == 6 and b & active[i] == b
            label = b
            while True:
                support[label] = support.get(label,0) | (1<<i)
                if not label:
                    break
                label = (label-1) & b
    assert all(t.bit_count() == 1 for k,t in support.items() if k.bit_count() == 6)
    for t in set(support.values()):
        if t.bit_count() > 1:
            assert len(walk(next(bits(t)),t)) == t.bit_count()
    print(f'm={m} d=6 facets={len(rows)} vertices={N} edges={sum(a.bit_count() for a in adj)//2} '
          f'levels={[Counter(distance.values())[j] for j in range(5)]} '
          f'shell_high_pairs={diametral} low_middle_pairs={other} labels_forced={len(required)} max_per_basis={cap} '
          f'bases_per_middle={m//4} connected_labels={len(support)}')


if __name__ == '__main__':
    for m in (4,8,12,16):
        verify(m)
