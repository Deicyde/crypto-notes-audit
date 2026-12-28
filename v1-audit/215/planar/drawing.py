"""Exact column checks for the C7 drawing in Drawing.md. No external packages."""
from fractions import Fraction as F


def marked(x, H):
    """Test H f(x/H) >= 1 directly at an integer abscissa."""
    if not x:
        return False
    R = min(1 << (x.bit_length() - 1), H // 2)
    assert R <= x <= 2 * R
    linear = R * (3*x - 2*R) >= 64*H
    tent = R - 2*abs(2*x - 3*R) >= 8
    return linear or tent


def columns(t):
    H = 16 * 4**t
    assert 3*64 < H
    # For each integer point at height >= 1, take its own column and
    # the previous one. A companion half a unit to the left is near enough.
    # Integer interval endpoints in the proof make this check exact.
    runs = []
    for x in range(H + 1):
        if not marked(x, H):
            continue
        if runs and runs[-1][1] + 1 >= x - 1:
            runs[-1] = (runs[-1][0], x)
        else:
            runs.append((x - 1, x))
    expected = []
    for j in range(2*t+1, t-1, -1):
        R = H >> j
        expected.append((5*R//4 + 1, 7*R//4 - 2))
    expected.append(((H >> (t-1))-1, H))
    assert runs == expected and len(runs) == t + 3
    assert all(left[1]+1 < right[0] for left,right in zip(runs, runs[1:]))
    print('t =', t, 'mesh 1/' + str(H), 'components', len(runs),
          'root component columns', runs[-1])
    if t == 2:
        print('  All column intervals:', runs)


def box(a,b):
    return tuple((min(i,j),max(i,j)) for i,j in zip(a,b))


def apart(A,B):
    return max(max(0,l-y,x-r) for (l,r),(x,y) in zip(A,B))


def gap():
    # Enclose the exceptional middle third in a box. The rest is rectilinear.
    # Check distinct stars, distinct links and nonincident star-link pairs.
    points = [(1,1),(2,0),(3,0),(3,2),(2,2),(1,2),(1,F(3,2))]
    stars = [[box(p,p)] for p in points]
    stars[0].append(box((1,F(1,64)),points[0]))
    stars[1].append(box((0,0),points[1]))
    links = [[box((0,0),(1,F(1,8)))]]
    for i in range(1,7):
        j = (i+1)%7
        a,b = points[i],points[j]
        u = tuple(F(2*x+y,3) for x,y in zip(a,b))
        v = tuple(F(x+2*y,3) for x,y in zip(a,b))
        stars[i].append(box(a,u))
        links.append([box(u,v)])
        stars[j].append(box(v,b))
    pairs = [(s,t) for sets in (stars,links) for i,s in enumerate(sets) for t in sets[:i]]
    pairs += [(s,e) for i,s in enumerate(stars) for j,e in enumerate(links)
              if i not in (j,(j+1)%7)]
    bound = min(apart(A,B) for s,e in pairs for A in s for B in e)
    assert bound == F(1,64) and len(pairs) == 77
    print('Disjoint pairs',len(pairs),'minimum certified gap',bound)


gap()
for t in range(2,9):
    columns(t)
