"""Finite tests for the extremal support and completion arguments."""
from itertools import combinations, product


def rank(rows):
    # Exact row elimination over Q, without division.
    pivots = {}
    for v in rows:
        for i in range(len(v)):
            # a must be read after any earlier elimination in this row.
            a = v[i]
            if a == 0:
                continue
            if i not in pivots:
                pivots[i] = v
                break
            w = pivots[i]
            v = [w[i]*x-a*y for x,y in zip(v,w)]
    return len(pivots)


def constraints(points):
    # Keep one representative of each nonconstant column modulo complementation.
    by_signature, eqs = {}, []
    for i, values in enumerate(zip(*points)):
        v0 = values[0]
        key = tuple(x ^ v0 for x in values)
        if not any(key):
            eqs.append((i,None,v0))
        elif key in by_signature:
            j, t0 = by_signature[key]
            eqs.append((i,j,v0 ^ t0))
        else:
            by_signature[key] = (i,v0)
    return len(by_signature),eqs


def completion(eqs, x):
    val = 0
    for j, (i,ref,b) in enumerate(eqs):
        if ref is None:
            residual = x[i]-b
        elif b == 0:
            residual = x[i]-x[ref]
        else:
            residual = x[i]+x[ref]-1
        assert residual in (-1,0,1)
        val += (1 << j)*residual
    return val == 0


def exhaustive(n):
    cube = list(product((0,1), repeat=n))
    k = n//2
    d = n-k
    large = [mask for mask in product((0,1), repeat=n) if sum(mask) > d]
    characters = {v: [(-1)**sum(x*i for x,i in zip(v,m)) for m in large] for v in cube}
    tested, count = 0,0
    for S in combinations(cube, 1 << k):
        tested += 1
        # A nonzero function of degree <= d vanishing off S exists exactly
        # when these columns of the Walsh constraints are dependent.
        possible = rank([characters[x] for x in S]) < len(S)
        free, eqs = constraints(S)
        assert possible == (free == k)
        if possible:
            count += 1
            assert len(eqs) == d
            assert tuple(x for x in cube if completion(eqs,x)) == S
    print(f"n={n}: {tested} candidate supports, {count} extremal, all completed exactly.")


def pairing(n):
    d = (n+1)//2
    counts = [0]*(d+1)
    holes = 0
    for x in product((0,1),repeat=n):
        y = x+(0,)
        hit = [j for j in range(d) if y[2*j] == y[2*j+1]]
        holes += not hit
        if sum(x) == d:
            hit.append(d)
        assert hit
        if len(hit) == 1:
            counts[hit[0]] += 1
    assert holes == 1 << (n//2)
    assert all(c == holes for c in counts)


for dim in range(1,6):
    exhaustive(dim)
for dim in range(1,17):
    pairing(dim)
print("Pairing without the last row, and every single-row deletion, hit the threshold for n=1..16.")

sizes = [0,0,0]
for x in product((0,1), repeat=4):
    a,b,c,d = [2*v-1 for v in x]
    hits = [a+b+c == d, a+b+c == -d, (b-a)+2*(c-a) == 0]
    assert sum(hits) == 1
    sizes[hits.index(True)] += 1
assert sizes == [6,6,4]
print(f"Non-pairing optimum in dimension four partitions the cube, private counts {sizes}.")
