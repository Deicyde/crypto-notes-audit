"""Check the signed relation, high coefficients and pointwise error in Note 209."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, factorial, isqrt, prod


def columns(t):
    # Common denominator 2^(t+2). All inactive pairs use the same fresh fair bit.
    den = 1 << (t+2)
    weights = [1] + [v for j in range(t+1) for v in (1 << j, -(1 << j))]
    atoms = [((0,) + (b,)*(2*t+2), den//4) for b in (0, 1)]
    for j in range(t+1):
        head = (1,) + (1, 0)*j + (0, 1)
        if j == t:
            atoms.append((head, 2))
        else:
            atoms += [(head + (b,)*(2*(t-j)), 1 << (t-j-1)) for b in (0, 1)]
    assert sum(weights) == 1 and sum(p for col, p in atoms) == den
    assert all(sum(a*b for a, b in zip(weights, col)) == 0 for col, p in atoms)
    bias = [sum(col[i]*p for col, p in atoms)-den//2 for i in range(len(weights))]
    assert bias == [0]*(2*t+1)+[-1, 1]
    return weights, atoms, den


def check(n):
    t = (n-1).bit_length()
    t = (t+1)//2
    assert 4**(t-1) < n <= 4**t
    weights, atoms, den = columns(t)
    N, m = 2**n, len(atoms)
    B = isqrt(2*t)+4
    H = den//2
    # Ratio to uniform at a given weight for a positively biased row.
    lr = [(H+1)**k*(H-1)**(n-k) for k in range(n+1)]
    cap = B*H**n
    small = n <= 5
    tests = product(range(m), repeat=n) if small else combinations_with_replacement(range(m), n)
    total = kept = jobs = 0
    errors = [0]*(N if small else n+1)
    for ids in tests:
        jobs += 1
        ways = 1 if small else factorial(n)//prod(factorial(ids.count(i)) for i in set(ids))
        mass = ways * prod(atoms[i][1] for i in ids)
        total += mass
        rows = [sum(bit << j for j, bit in enumerate(row))
                for row in zip(*(atoms[i][0] for i in ids))]
        corr = {}
        for row, coeff in zip(rows, weights):
            corr[row] = corr.get(row, 0) + coeff
        assert sum(corr.values()) == 1
        assert all(sum(w for x, w in corr.items() if (x >> j) & 1) == 0 for j in range(n))
        if small:
            table = [int(x != 0)+(-1)**x.bit_count()*corr.get(x, 0) for x in range(N)]
            assert [x for x, v in enumerate(table) if v != int(x != 0)] == sorted(x for x in corr if corr[x])
            for bit in range(n):
                for x in range(N):
                    if x & (1 << bit):
                        table[x] -= table[x ^ (1 << bit)]
            assert all(v == 0 for x, v in enumerate(table) if x.bit_count() >= n-1)
        if max(lr[n-rows[-2].bit_count()], lr[rows[-1].bit_count()]) > cap:
            continue
        kept += mass
        for x, w in corr.items():
            if w:
                errors[x if small else x.bit_count()] += mass
    assert total == den**n
    assert Q(kept, total) >= 1-Q(8, 3*B)
    if small:
        layer = [errors[2**j-1] for j in range(n+1)]
        assert all(errors[x] == layer[x.bit_count()] for x in range(N))
        worst = Q(max(errors), kept)
    else:
        worst = max(Q(e, kept*comb(n, k)) for k, e in enumerate(errors))
    assert worst <= Q(2*t+1+2*B, N)/(1-Q(8, 3*B))
    print(n, 'matrices' if small else 'column multisets', jobs, 'retained', Q(kept,total), 'worst error', worst)


if __name__ == '__main__':
    for t in range(1, 33):
        columns(t)
    for n in range(2, 17):
        check(n)
