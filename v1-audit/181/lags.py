"""Check the support cutoff and signed matrix criterion. Standard Python 3.10+."""
from functools import lru_cache
from itertools import permutations, product
from math import gcd, lcm


def table(rows):
    # The union of the neighborhoods selected by each possible bit mask.
    out = [0]
    for row in rows:
        out += [x | row for x in out]
    return out


def graph_check(n, edges):
    bound = (n - 1)**2 + 1
    power = tuple(1 << i for i in range(n))
    action = table(edges)
    powers = [power]
    for _ in range(bound):
        powers.append(tuple(action[x] for x in powers[-1]))

    # Reachability and all returns of length <= n include every simple cycle.
    reach = [0] * n
    for p in powers[:n+1]:
        reach = [u | v for u, v in zip(reach, p)]
    period = 1
    for i in range(n):
        component = [j for j in range(n) if reach[i] >> j & reach[j] >> i & 1]
        g = gcd(*(k for k in range(1, n+1)
                  if any(powers[k][j] >> j & 1 for j in component)))
        period = lcm(period, g or 1)

    k, power, seen = bound, powers[-1], set()
    while (power, k % period) not in seen:
        seen.add((power, k % period))
        square = table(power)
        double = tuple(square[x] for x in power)
        transitive = all(y & ~x == 0 for x, y in zip(power, double))
        assert transitive == (double == power) == (k % period == 0), (n, edges, k)
        k, power = k + 1, tuple(action[x] for x in power)
    prev = powers[bound-1]
    square = table(prev)
    return (bound-1) % period == 0 and any(square[x] & ~x for x in prev)


def graphs():
    for n in range(1, 5):
        misses = sum(graph_check(n, a) for a in product(range(1 << n), repeat=n))
        print(f'n={n}: all {1 << (n*n)} graphs, cutoff {(n-1)**2+1}, '
              f'failures one earlier despite divisibility: {misses}')
        if n > 1:
            assert graph_check(n, tuple(1 << (i+1) for i in range(n-1)) + (3,))


@lru_cache(None)
def mul(x, y):
    return tuple(tuple(sum(a*b for a, b in zip(r, c)) for c in zip(*y)) for r in x)


def matrices(n, m, domain):
    for seq in product(domain, repeat=n*m):
        yield tuple(seq[i:i+m] for i in range(0, n*m, m))


def rank(rows):
    if len(rows[0]) == 2 and any(a*d != b*c for (a,b),(c,d) in product(rows, repeat=2)):
        return 2
    return int(any(any(r) for r in rows))


@lru_cache(None)
def spans(a, r, b):
    # Is the rational module map filtered? For order <= 2, use powers of 2.
    def pieces(t):
        square = mul(t, t)
        return set(frozenset(j for j, x in enumerate(row) if x)
                   for i, row in enumerate(square) if row[i])
    left, right = list(pieces(a)), pieces(b)
    if len(left) != len(right):
        return False
    target = mul(b, b)
    rows = mul(r, target)
    for pairing in permutations(right):
        if any((x <= y) != (u <= v) for (x,u),(y,v) in product(zip(left,pairing), repeat=2)):
            continue
        for src, dst in zip(left, pairing):
            p, q = [rows[i] for i in src], [target[i] for i in dst]
            if not rank(p) == rank(q) == rank(p+q):
                break
        else:
            return True
    return False


def included(x, y, z):
    return all(not v or all(not w or z[i][k] for k,w in enumerate(y[j]))
               for i,row in enumerate(x) for j,v in enumerate(row))


def signed():
    total = true = false = lost = early = 0
    for n,m in product((1,2), repeat=2):
        for a,b in product(matrices(n,n,(0,1)), matrices(m,m,(0,1))):
            rs = [r for r in matrices(n,m,(-1,0,1)) if mul(a,r)==mul(r,b)]
            ss = [s for s in matrices(m,n,(-1,0,1)) if mul(b,s)==mul(s,a)]
            for ell in (1,2,3):
                ap,bp = a,b
                for _ in range(ell-1):
                    ap,bp = mul(a,ap),mul(b,bp)
                for r,s in product(rs,ss):
                    if mul(r,s) != ap or mul(s,r) != bp:
                        continue
                    total += 1
                    good = spans(a,r,b)
                    for d,e in product(range(4), repeat=2):
                        x,y = r,s
                        for _ in range(d):
                            x = mul(x,b)
                        for _ in range(e):
                            y = mul(y,a)
                        xy,yx = mul(x,y),mul(y,x)
                        trans = included(xy,xy,xy) and included(yx,yx,yx)
                        ok = trans and included(x,y,xy) and included(y,x,yx)
                        assert not ok or good
                        stable = all(rank(list(t)+list(z)) == rank(t)
                                     for t,z in [(mul(b,b),x),(mul(a,a),y)])
                        if stable:
                            assert ok == (good and trans)
                            true += ok
                            false += not ok
                            early += min(d,e) < max(n,m)
                        else:
                            lost += good and trans and not ok
    print(f'{total} signed pairs with lag in 1..3 and orders in 1..2')
    print(f'stable rows: {true} passing, {false} failing, {early} cases before both delays reach N')
    print(f'unstable rows: {lost} failures with good module and transitive products')


if __name__ == '__main__':
    graphs()
    signed()
