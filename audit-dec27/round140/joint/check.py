"""Finite independent checks of the ordered selector family. Python 3.10+."""
from itertools import product
from functools import cache
from math import prod


def L(m, k):
    return (m**k-1)//(m-1)


def F(m, k, r):
    a, b = divmod(k, r)
    return r*L(m, a) + b*m**a


def joint(m, h, G, r):
    if r == 1:
        return G + L(m, h)
    return min(L(m, d) + max(G, F(m, h-d, r-1)) for d in range(1, h+1))


def literal_table(A, B, m):
    h = min(A, B)
    earlier = B <= A
    rows, width = (A-1, B) if earlier else (A, B-1)
    G = rows*width
    count = m**h + 2
    yes, no = (0, 1) if earlier else (count-2, count-1)
    values = [m+1] + [2]*G + [m]*(L(m, h)-1)
    points = list(product(*(range(n) for n in values)))
    masks = [[0]*n for n in values]
    allowed = [0]*count
    degrees = [[0]*len(points) for _ in range(count)]
    witnesses = []
    labels = []
    for ix, x in enumerate(points):
        for j, val in enumerate(x):
            masks[j][val] |= 1 << ix
        y = x[0]
        data = [range(1 + i*width, 1 + (i+1)*width) for i in range(rows)]
        ones = [next((j for j in block if x[j]), None) for block in data]
        zeros = ones.count(None)
        a = [0]*count
        b = [0]*count
        a[yes] = int(not zeros and (not earlier or y == 0))
        a[no] = int(not earlier or y == 0)
        b[yes] = int(earlier or y == 0)
        b[no] = zeros*b[yes]
        gate = [0] if earlier else []
        if a[yes]:
            witnesses.append((ix, yes, gate+ones))
        if a[no]:
            witnesses.append((ix, no, gate))
        if y:
            node = y
            reads = [0]
            for _ in range(1, h):
                j = G+node
                reads.append(j)
                node = 1 + m*node + x[j]
            k = node-L(m, h) + 2*earlier
            a[k] = b[k] = 1
            witnesses.append((ix, k, reads))
        az = [i for i, w in enumerate(a) if w]
        bz = [i for i, w in enumerate(b) if w]
        assert set(az) & set(bz) == {min(az)} and min(az) == max(bz)
        labels.append(min(az))
        for i in az:
            allowed[i] |= 1 << ix
        for i in bz:
            degrees[i][ix] = b[i]
    # Check each proposed support certificate against every extension.
    assert sum(x.bit_count() for x in allowed) == len(witnesses)
    for ix, k, reads in witnesses:
        assert len(reads) <= A
        subcube = (1 << len(points))-1
        for j in reads:
            subcube &= masks[j][points[ix][j]]
        assert (subcube >> ix) & 1 and subcube & ~allowed[k] == 0
    # Expand each b in indicators 1[x_i=t] for nonbaseline t.
    # Apply one-coordinate differences against the zero slice.
    for table in degrees:
        for j in range(len(values)):
            stride = prod(values[j+1:])
            for ix, x in enumerate(points):
                if x[j]:
                    table[ix] -= table[ix-x[j]*stride]
        assert max((sum(t != 0 for t in x) for x, c in zip(points, table) if c), default=0) <= B
    return values, points, labels


def brute_two_round(values, points, labels):
    # On each subcube the exact nonadaptive cost counts free coordinates
    # sensitive somewhere in that subcube. A sensitive edge in a free
    # direction stays within the subcube. Compute their union by grouping.
    masks = [0]*len(points)
    for j, n in enumerate(values):
        stride = prod(values[j+1:])
        for i, x in enumerate(points):
            z = i-x[j]*stride
            if any(labels[z+t*stride] != labels[i] for t in range(n)):
                masks[i] |= 1 << j
    n = len(values)
    one = 0
    for s in masks:
        one |= s
    assert one == (1 << n)-1
    subproblems = 0

    def visit(j, retained, current):
        nonlocal subproblems
        if j == n:
            subproblems += 1
            return retained.bit_count() + max((s & ~retained).bit_count() for s in current)
        keep = visit(j+1, retained | (1 << j), current)
        stride = prod(values[j+1:])
        block = values[j]*stride
        projected = []
        for i in range(0, len(current), block):
            for z in range(i, i+stride):
                val = 0
                for k in range(z, z+block, stride):
                    val |= current[k]
                projected.append(val)
        omit = visit(j+1, retained, projected)
        return min(keep, omit)

    two = visit(0, 0, masks)
    assert subproblems == 2**n
    return one.bit_count(), two, subproblems


def check_family(A, B, m):
    values, points, labels = literal_table(A, B, m)
    h, G = min(A, B), A*B-min(A, B)
    one, two, batches = brute_two_round(values, points, labels)
    assert one == joint(m, h, G, 1) and two == joint(m, h, G, 2)
    print(f"A={A} B={B} m={m} inputs={len(points)} first_batches={batches} Q1={one} Q2={two}")


@cache
def schedule(m, h, r):
    if r == 1:
        return L(m, h)
    return min(L(m, i)+schedule(m, h-i, r-1) for i in range(h+1))


def arithmetic():
    checked = 0
    for A, B in product(range(2, 10), repeat=2):
        h = min(A, B)
        G = A*B-h
        assert G >= h
        for m in sorted({2, 3, 4, G+1, G+2, A*B+1}):
            for r in range(1, h+2):
                assert F(m, h, r) == schedule(m, h, r)
                q = joint(m, h, G, r)
                if r >= h:
                    assert q == G+1
                if m >= G+2 and r < h:
                    assert q > A*B
                    if r >= 2:
                        assert q == F(m, h, r)
                checked += 1
    assert joint(3, 4, 12, 2) == 14 > max(13, F(3, 4, 2))
    print("numeric schedules checked =", checked)
    print("A=B=4 m=3 r=2 combined=14 grid_with_selector=13 pointer=8")


if __name__ == "__main__":
    for params in [(2, 2, 4), (2, 3, 3), (3, 2, 3), (3, 3, 2)]:
        check_family(*params)
    arithmetic()
