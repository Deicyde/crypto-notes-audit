"""Independent exhaustive tests of the smallest allowed clouds, d=4, t=0.
Rows are cycles, diagonal positions are ports. A vertex is numbered
4*cycle + position, with index (old vertex, Bool) ordered lexicographically.
"""
from fractions import Fraction as Q
from itertools import permutations


def mask(i, j):
    return (1 << i) + (1 << j)


def sides(order, vertex, edge):
    d = 4
    pairs = [mask(4*i+j, 4*i+k) for i in range(d)
             for j, k in zip(order, order[1:] + order[:1])]
    pairs += [mask(4*i+j, 4*j+i) for i in range(d) for j in range(i)]
    # Ports labelled by a nonneighbor (including self) are locally paired.
    pairs += [mask(10*w, 10*w+5) for w in (0, 1) if w == vertex or not edge]
    assert len(pairs) == 24 - edge
    ext = 10*(1-vertex)
    groups = {}
    covered = 0
    for s in range(1 << 16):
        rows = [(s >> (4*i)) & 15 for i in range(4)]
        a, b = rows.count(15), rows.count(0)
        r = 4-max(a, b)
        local = sum(0 < (s & pair) < pair for pair in pairs)
        ports = ((s >> ext) & 1) + 2*((s >> (ext+5)) & 1) if edge else 0
        options = (0, 1) if a == b else (int(a > b),)
        covered += 1
        for side in options:
            key = (s.bit_count(), side, ports)
            # For each pair of keys, crossing links and both denominators
            # are fixed. Store both minima independently. Never assume the
            # same local assignment attains them.
            cost, leftover, n = groups.get(key, (100, 100, 0))
            groups[key] = (min(cost, local), min(leftover, local-r), n+1)
    assert covered == 65536
    return groups


def test(edge, order):
    first = sides(order, 0, edge)
    second = sides(order, 1, edge)
    optimum = Q(1)
    bisect = 100
    counted = 0
    for (s, x, e), (a, f, n) in first.items():
        for (t, y, k), (b, g, m) in second.items():
            counted += n*m
            links = (e ^ k).bit_count()
            c = a+b+links
            p = edge * (x != y)
            assert f+g+links >= 2*p  # C - R >= 2p
            whole = s in (0, 16) and t in (0, 16)
            if whole:
                assert c == 2*p
            if s+t == 16:
                bisect = min(bisect, c)
                if 2*c < 4:
                    assert x != y
            if s+t in (0, 32):
                continue
            scaled = Q(c*4**4, 2*(s+t)*(32-s-t))
            if scaled <= 1:
                assert x != y and p <= scaled
                if not whole:
                    assert p < scaled
            optimum = min(optimum, scaled)
    assert counted >= 2**32
    assert optimum == edge and bisect == 2*edge
    return counted


def margins():
    k = 5610
    g = Q(1, 2**63)
    assert 2*Q(2**24, 2**89) + g/2 == g
    assert 2*k*k + 2**24 < 2**27
    assert (1 + Q(1, 2**93))*2**27 / 2**110 < Q(1, 8)
    # Maximal residual cost allowance for the sparse inverse, per row.
    cap = g/2 + 2*2**27*((1+Q(1, 2**93))*(1+Q(1, 2**96))-1)
    assert cap < Q(7, 8)*g
    assert Q(k*k, 8) < Q(2*k*k, 9)
    assert (1+Q(1, 2**93))*(1+Q(1, 2**96))*(1-Q(1, 2**92)) < 1
    print("sparse residual upper bound / g =", cap/g, "< 7/8")


if __name__ == "__main__":
    margins()
    for edge in (False, True):
        counts = [test(edge, (0,)+order) for order in permutations((1, 2, 3))]
        print("v=2 d=4 old_edges=%d orders=%d cuts_per_order=%d choices_per_order=%s"
              % (edge, len(counts), 2**32, sorted(set(counts))))
    print("cost payment, balance below cutoff, properness, strict sparse inverse and both optima passed")
