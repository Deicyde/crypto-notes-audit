"""Independent finite checks for the wheel characterization and added rim edges."""
from itertools import combinations, product


def supports(m):
    for mask in range(1 << m):
        yield {x for x in range(m) if mask >> x & 1}


def wheel_cases():
    tests = 0
    for m in range(1, 11):
        for a in supports(m):
            # Record the reachable pairs (start, end) after each positive number of steps.
            pairs = {(x, x) for x in a}
            neighbor = any((x+1) % m in a for x in a)
            for n in range(1, 2*m+2):
                pairs = {(x, (y+s) % m) for x, y in pairs for s in (-1, 1) if (y+s) % m in a}
                closed = any(x == y for x, y in pairs)
                expected = (m % 2 == 1 and n >= m and len(a) == m) if n % 2 else neighbor
                assert closed == expected
                tests += 1
    print('cyclic support tests', tests)


def edges(n, m):
    # For each net vector modulo m store the least edge count.
    # Each unordered pair independently has three possible states.
    zero = (0,)*n
    best = {zero: 0}
    for u, v in combinations(range(n), 2):
        out = best.copy()
        for vector, cost in best.items():
            for sign in (-1, 1):
                z = list(vector)
                z[u], z[v] = (z[u]-sign) % m, (z[v]+sign) % m
                z = tuple(z)
                out[z] = min(out.get(z, n*n), cost+1)
        best = out
    assert len(best) == m**(n-1)
    choices = [s for s in product((-1, 1), repeat=n) if sum(s) % m == 0]
    cases = 0
    for a in supports(m):
        if not a:
            continue
        optimum = n*n
        for seq in product(a, repeat=n):
            delta = [seq[j]-seq[j-1] for j in range(n)]
            for s in choices:
                request = tuple((x-y) % m for x, y in zip(delta, s))
                optimum = min(optimum, best[request])
        extra = 0 if any((x+1) % m in a for x in a) else (n-m)//2
        assert optimum == m-len(a)+extra, (n, m, a, optimum)
        cases += 1
    print('n', n, 'm', m, 'net vectors', len(best), 'nonempty supports', cases)


def concrete(k, i, lost_pairs):
    m, n = 2*k+1, 4*k+1
    blocked = {(sign*(1+i+2*j)) % m for sign in (-1, 1) for j in range(lost_pairs)}
    a = set(range(m)) - blocked
    # The data are supported terminal currents. No use of the criterion or edge cost formula.
    def works(arcs, extra_spoke=False):
        delta = [0]*n
        for x, y in arcs:
            delta[x] -= 1
            delta[y] += 1
        for root in a:
            ends = {root}
            for j in range(n):
                steps = (-2, 0, 2) if extra_spoke and j == 0 else (-1, 1)
                ends = {(v+s+delta[j]) % m for v in ends for s in steps} & a
                if not ends:
                    break
            if root in ends:
                return True
        return False
    assert not works([])
    assert works([], True)
    # Go once around the residue cycle and backtrack at the end.
    start = next(x for x in sorted(a) if (x-1) % m in a)
    path = [(start+j) % m for j in range(m)] + [start, (start-1) % m]*((n-m)//2)
    arcs = [(j, (j+1) % n) for j, t in enumerate(path) if t in blocked]
    actual = [(t - int(t in blocked)) % m for t in path]
    assert set(actual) <= a and len(arcs) == len(blocked)
    assert works(arcs)
    print('k', k, 'i', i, 'direct rim arcs', len(arcs), 'one doubled spoke works')
    if k <= 5:
        one = list((x, y) for x in range(n) for y in range(n) if x != y)
        assert not any(works([e]) for e in one)
        successful = sum(works([e, f]) for e, f in combinations(one, 2) if e != f[::-1])
        print('single directed edges excluded', len(one), 'successful directed simple pairs', successful)
        assert successful > 0


if __name__ == '__main__':
    wheel_cases()
    for n, m in [(3,3), (5,3), (5,5), (7,3)]:
        edges(n, m)
    for k, i, pairs in [(3,0,1), (5,1,1), (17,0,2), (19,1,2), (31,0,3), (33,1,3)]:
        concrete(k, i, pairs)
