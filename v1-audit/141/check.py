"""Exact Boolean survivor tests using all-one moments. Python 3.10+."""
from itertools import combinations

# Bit zero is the switch; bits 1..7 are points, bits 8..10 their three auxiliaries.
N = 11
LINES = [t for t in combinations(range(1, 8), 3) if t[0] ^ t[1] ^ t[2] == 0]
GATES = [(7+c, c, 0) for c in (1, 2, 3)]
for line in LINES:
    c = min(line)
    assert 1 <= c <= 3
    a, b = [x for x in line if x != c]
    GATES.append((a, b, 7+c))


def legal(scope, ones):
    for a, b, c in GATES:
        if (scope >> a) & (scope >> b) & (scope >> c) & 1:
            if ((ones >> a) & 1) + ((ones >> b) & 1) != ((ones >> c) & 1):
                return False
    return True


def subsets(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t - 1) & s


def reduce_row(row, pivots, p):
    row = row.copy()
    while row:
        key = max(row)
        if key not in pivots:
            scale = pow(row[key], -1, p)
            return {j: (v * scale) % p for j, v in row.items()}
        scale = row[key]
        for j, x in pivots[key].items():
            new = (row.get(j, 0) - scale * x) % p
            if new:
                row[j] = new
            else:
                row.pop(j, None)
    return {}


def insert(row, pivots, p):
    r = reduce_row(row, pivots, p)
    if r:
        pivots[max(r)] = r
    return bool(r)


def passing(k, support, p):
    # A mass on a scope equals the alternating sum of all-one moments over
    # supersets of its ones within that scope. This enforces all marginals.
    scopes = [s for s in range(1 << N) if s.bit_count() <= k]
    forbidden = {}
    for s in scopes:
        for t in subsets(s):
            if (s, t) not in support:
                insert({t | u: (-1)**u.bit_count() for u in subsets(s ^ t)}, forbidden, p)
    # To fix t on s, each moment on u ⊆ s must equal [u ⊆ t].
    # Pivot rows carry all target assignments' right sides
    # as a sparse map, with negative keys reserved for those right sides.
    kept = set()
    for s in scopes:
        targets = [t for t in subsets(s) if (s, t) in support]
        pivots = forbidden.copy()
        bad = set()
        for u in subsets(s):
            row = {u: 1}
            row.update({-1-t: 1 for t in targets if t & u == u})
            r = reduce_row(row, pivots, p)
            if r and max(r) < 0:
                bad.update(-1-j for j in r)
            elif r:
                pivots[max(r)] = r
        kept.update((s, t) for t in targets if t not in bad)
    return kept


def run(k, primes):
    z = {(s, t) for s in range(1 << N) if s.bit_count() <= k for t in subsets(s) if legal(s, t)}
    counts = [len(z)]
    while True:
        keep = set.intersection(*(passing(k, z, p) for p in primes))
        if keep == z:
            break
        z = keep
        counts.append(len(z))
    print(f"k={k} primes={primes} counts through last change={counts}, switch=1 survives: {(1,1) in z}")
    return z


def main():
    assert len(LINES) == 7 and len(GATES) == 10
    assert [t for t in range(1 << N) if legal((1 << N)-1, t)] == [0]
    print("gates (a,b,c) require a+b=c, switch index 0:", GATES)
    print("one solution among 2048, the all-zero assignment")
    z2, z3 = run(3, [2]), run(3, [2, 3])
    assert (1, 1) in z2 and z3 < z2
    assert z3 == {(s, 0) for s in range(1 << N) if s.bit_count() <= 3}
    z4 = run(4, [2])
    assert z4 == {(s, 0) for s in range(1 << N) if s.bit_count() <= 4}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
