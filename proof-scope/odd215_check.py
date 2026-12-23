"""Finite checks for Note 215 using exact integers and rational numbers."""
from fractions import Fraction as Q
from itertools import combinations, product


def imbalances(n, edges):
    # Enumerate attainable vertex divergences, preserving parallel edges.
    states = {(0,)*n}
    for u, v in edges:
        nxt = set()
        for row in states:
            for sign in (1, -1):
                new = list(row)
                new[u] += sign
                new[v] -= sign
                nxt.add(tuple(new))
        states = nxt
    return states


def cut_scores(n, edges):
    """The exact optimum over the directed cuts by circulation feasibility."""
    # Each cut occurs once, with vertex zero on the other side.
    cuts = []
    for index in range(1, 1 << (n-1)):
        S = {v for v in range(1, n) if (index >> (v-1)) & 1}
        size = sum((u in S) != (v in S) for u, v in edges)
        if size:
            cuts.append((S, size))
    cuts.sort(key=lambda x: x[1])
    deg = [sum((u == i)+(v == i) for u, v in edges) for i in range(n)]
    h = sum(x % 2 for x in deg)
    lam = min((c for _, c in cuts if c % 2), default=None)
    assert (lam is None) == (h == 0)
    data = imbalances(n, edges)
    # Minimize the worst d/c. Stop once this orientation cannot improve it.
    best, denom = 1, 1
    for row in data:
        x, y = 0, 1
        for S, c in cuts:
            d = abs(sum(row[v] for v in S))
            if d*denom >= c*best:
                break
            if d*y > x*c:
                x, y = d, c
        else:
            best, denom = x, y
    phi = None if best == denom else Q(2*denom, denom-best)
    for m in (3, 5, 7):
        has_orientation = any(all(t % m == 0 for t in row) for row in data)
        assert has_orientation == (m*best <= denom)
        if lam is not None and lam >= 2*m-1 and h <= 2*m+6:
            assert has_orientation
    if not h:
        assert phi == 2
    elif lam == 1:
        assert phi is None
    else:
        assert phi <= Q(2*lam*h, (lam-2)*h+2)
        if h <= 18:
            assert phi <= 5
    return phi


def complete_flow(q):
    # Each edge has a direction and positive integer magnitude. Divide by q-1.
    n = 2*q
    edges = [(u, (u+d) % n) for u in range(n) for d in range(1, q)]
    edges += [(u, u+q) for u in range(q)]
    assert len({tuple(sorted(e)) for e in edges}) == len(edges) == q*(2*q-1)
    net = [0]*n
    for u, v in edges:
        w = q if (u < q) == (v < q) else q-1 if u < q else q+1
        assert q-1 <= w <= q+1
        net[u] += w
        net[v] -= w
    assert not any(net)
    return Q(2*q, q-1)


def first_miss(a, b, lam):
    assert 2*a == b*lam+1 and a % 2 and b % 2
    for h in range(2, 2*a+24, 2):
        for d in range(1, h//2+1):
            c = (lam*h*d+2*(h-1)-1)//(2*(h-1))
            c += (d-c) % 2
            if a*d > b*c:
                return h, d, c
    raise ValueError('No failed arithmetic test in the specified range.')


def main():
    for n, maximum in ((5, 1), (4, 2)):
        pairs = list(combinations(range(n), 2))
        counts = [0, 0, 0]
        for mults in product(range(maximum+1), repeat=len(pairs)):
            edges = [e for e, t in zip(pairs, mults) for _ in range(t)]
            phi = cut_scores(n, edges)
            counts[0 if phi is None else 1 if phi == 2 else 2] += 1
        print(f'n={n}, multiplicities 0..{maximum}: {sum(counts)} graphs, '
              f'no circular flow / optimum 2 / above 2 = {counts}')
    for q in range(2, 65):
        r = complete_flow(q)
        h, lam = 2*q, 2*q-1
        assert r == Q(2*lam*h, (lam-2)*h+2)
    assert complete_flow(4) == Q(8, 3) < Q(14, 5)
    print('Complete graph currents verified for q=2..64, including K8 at 8/3.')
    assert first_miss(5, 3, 3) == (20, 10, 16)
    for m in range(3, 128, 2):
        h, d, c = first_miss(m, 1, 2*m-1)
        assert (h, d, c) == (2*m+8, m+4, m*(m+4)-2)
    print('First arithmetic misses (h,d,c), without claiming graph counterexamples:')
    print('  five-flow:', first_miss(5, 3, 3))
    print('  modulo three:', first_miss(3, 1, 5))
    print('  modulo m: (2m+8, m+4, m(m+4)-2) for odd m=3..127')
    for k in range(1, 101):
        assert (4*k+10)*(4*k-1) == 2*(8*k**2+18*k-3)-4
    print('Planar obstruction lower orders, k=2,3,4:', [8*k*k+18*k-3 for k in (2, 3, 4)])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to retain the checks.')
    main()
