"""Finite checks for Note 153. Python 3.10+ with no dependencies.

Use integer masses on local encoded negative tables, including all possible
injections and all masks. Values (color, index) are encoded color*J + index.
Both choices of the h0 index use zero-based numbering. These tiny parameters test
the encoding, not the numerical hypotheses of the matching lower bound.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial

D = 2
J = 2
T = D * J
Q = range(T)
PAIRS = tuple(product(Q, repeat=2))
# mu({bottom}) = 1/4, mu({w}) = 1/(4*T*T), mu({bottom,w}) = 1/(2*T*T).
ALLOWED = [((None,), T*T)] + [((w,), 1) for w in PAIRS] + [((None, w), 2) for w in PAIRS]


def decoys():
    # Draw the allowed set, then a uniform member. Do not assume the marginal.
    law = Counter()
    for y, weight in ALLOWED:
        for entry in y:
            law[entry] += weight // len(y)
    assert sum(law.values()) == 4*T*T
    assert law[None] == 2*T*T and all(law[w] == 2 for w in PAIRS)
    return law


def detector(table, eligible):
    # Construct diagonal graph bits, then use only positive AND and OR gates.
    other = []
    for w in table:
        plus, minus = w if w is not None else (-1, -1)
        bits = {(q, r): ((q == minus) == (r == plus)) for q, r in PAIRS}
        high = [any(bits[q, r] and bits[q, s] for r, s in combinations(Q, 2))
                for q in eligible]
        other.append(all(high))
    return tuple(l for l in range(len(table))
                 if all(h for r, h in enumerate(other) if r != l))


def candidates(table, eligible):
    return tuple(l for l, w in enumerate(table) if w is not None and w[1] in eligible)


def fixed(L, j, neighbor, b, color1_index=0):
    # Condition on the two color-zero indices. Integrate over all lambda,
    # injections and internal entries. The color-one index can be fixed.
    truth = b * J + (neighbor if b == 0 else color1_index)
    masks = Counter(perm.index(truth) for perm in permutations(Q))
    law = decoys()
    hist = Counter()
    for inj in permutations(range(L), J):
        act = inj[j]
        internal = sorted(set(range(L)) - set(inj))
        for plus, multiplicity in masks.items():
            for entries in product(law.items(), repeat=L-J):
                table = [None]*L
                table[act] = (plus, neighbor)
                mass = multiplicity
                for r, (w, weight) in zip(internal, entries):
                    table[r] = w
                    mass *= weight
                hist[tuple(table), act] += mass
    assert sum(hist.values()) == (factorial(L)//factorial(L-J) * factorial(T)
                                  * (4*T*T)**(L-J))
    return hist


def check_local(L, special):
    eligible = range(J) if special is None else (special,)
    p = F(len(eligible), 2*T)
    # For the closed-hole neighbor the actual index of h0 is known. Condition
    # on the local index j = 0, which is visible at h0. Test j = 1 as well.
    obs = defaultdict(Counter)
    for neighbor in eligible:
        h = fixed(L, 0, neighbor, 0)
        assert fixed(L, 1, neighbor, 0) == h
        for j1 in range(J):
            assert fixed(L, 0, neighbor, 1, j1) == h
        for (x, act), mass in h.items():
            obs[x][act] += mass

    histogram = Counter()
    successes = total = 0
    half = False
    for table, weights in obs.items():
        c = candidates(table, eligible)
        assert set(weights) == set(c) and len(set(weights.values())) == 1
        got = detector(table, eligible)
        assert got == (c if len(c) == 1 else ())
        half |= bool(got) and 2*sum(w is not None for w in table) == L
        histogram[len(c)-1] += sum(weights.values())
        total += sum(weights.values())
        successes += max(weights.values())
    assert half
    N = L-J
    for r in range(N+1):
        assert F(histogram[r], total) == comb(N, r)*p**r*(1-p)**(N-r)
    assert F(successes, total) == (1-(1-p)**(N+1))/(p*(N+1))
    print(f'L={L}, h0 index={special}, observations={len(obs)}, '
          f'forced={F(histogram[0], total)}, optimal guess={F(successes, total)}')


def check_pair():
    # Couple a pigeon and a hole paired by color zero. Use every joint choice
    # of indices, and do not assume the observations are independent.
    L = 3
    obs = defaultdict(Counter)
    tables = {(i, j): fixed(L, i, j, 0) for i,j in product(range(J), repeat=2)}
    for (i,j), h in tables.items():
        for (x, a), mass in h.items():
            for (z, b), weight in tables[j,i].items():
                obs[x,z][a,b] += mass * weight
    both = total = 0
    for (x,z), weights in obs.items():
        cx = candidates(x, range(J))
        cz = candidates(z, range(J))
        assert set(weights) == set(product(cx, cz)) and len(set(weights.values())) == 1
        mass = sum(weights.values())
        total += mass
        if len(cx) == len(cz) == 1:
            both += mass
    assert F(both,total) == (1-F(1, 2*D))**(2*(L-J))
    print(f'Coupled pair L={L}, observations={len(obs)}, both forced={F(both,total)}')


def check_quantifiers():
    # For every pair of internally allowed sets, test existence and universality
    # over the remaining choices, before averaging over the allowed sets.
    for eligible in (range(J), (0,)):
        always = possible = total = 0
        for (y, a), (z, b) in product(ALLOWED, repeat=2):
            def outcomes(plus):
                return {detector(((plus, 0), None, w, v), eligible)
                        for w, v in product(y, z)}
            projected = outcomes(0)
            assert all(outcomes(plus) == projected for plus in Q)
            always += a*b*(projected == {(0,)})
            possible += a*b*((0,) in projected)
            total += a*b
        r = F(len(eligible), T)
        assert F(always, total) == (1-3*r/4)**2
        assert F(possible, total) == (1-r/4)**2
        print(f'Eligible fraction={r}, forced for every x={F(always,total)}, '
              f'forced for some x={F(possible,total)}')


def check_wide_gate():
    # Fix j=0 and the identity mask. The first edge goes from plus (0,0)
    # to minus (1,0). Test all injections and all internal allowed sets.
    L = 4
    def present(w):
        return w is None or ((w[0] == 0) == (w[1] == J))

    projected = Counter()
    conditional = Counter()
    for inj in permutations(range(L), J):
        internal = sorted(set(range(L)) - set(inj))
        for layouts in product(ALLOWED, repeat=L-J):
            mass = 1
            for _, w in layouts:
                mass *= w
            possible = set()
            for b in range(D):
                for entries in product(*(y for y,_ in layouts)):
                    table = [None]*L
                    table[inj[0]] = (b*J, 0)
                    weight = mass
                    for i, w, (y, _) in zip(internal, entries, layouts):
                        table[i] = w
                        weight //= len(y)
                    if not present(table[0]):
                        possible.add(b)
                    if inj == (0,1) and b == 0:
                        conditional[tuple(table)] += weight
            projected[tuple(sorted(possible))] += mass

    total = sum(projected.values())
    assert set(projected) == {(), (0,), (0,1)}
    f, u = F(projected[0,],total), F(projected[0,1],total)
    assert f == F(1,L) and u == F(L-J,L)*F(3*(T-1), 2*T*T)
    nu = decoys()
    def baseline(table):
        mass = F(1)
        for w in table:
            mass *= F(nu[w], sum(nu.values()))
        return mass
    densities = {F(weight, sum(conditional.values())) / baseline(x)
                 for x, weight in conditional.items()}
    assert densities == {2**J*T*T}
    K = 4**J*T*T
    assert max(densities) <= K
    print(f'OR input projections: fixed={f}, free={u}, empty={1-f-u}, '
          f'conditional density={max(densities)}, K={K}')

    # Compute the output projected rejection set directly rather than simply
    # counting constrained coordinates. Repeat the test for all local types.
    v = 5
    dist = Counter()
    for events in product(projected, repeat=v):
        mass = 1
        for event in events:
            mass *= projected[event]
        accepted = set(product(*events))
        if accepted:
            point = next(iter(accepted))
            width = min(len(s) for r in range(v+1)
                        for s in combinations(range(v),r)
                        if all(x in accepted for x in product(range(D),repeat=v)
                               if all(x[i] == point[i] for i in s)))
            dist[width] += mass
    assert all(F(dist[r],total**v) == comb(v,r)*f**r*u**(v-r) for r in range(v+1))
    print(f'OR gate v={v}: full-width probability={F(dist[v],total**v)}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for special in (None, 0, 1):
        check_local(4, special)
    check_pair()
    check_quantifiers()
    check_wide_gate()
    d = 8**8
    assert d**4 >= 80
    print('All exact checks passed.')
