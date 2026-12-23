"""Small exact checks for Mass.md. Python 3.10 or later, no dependencies."""
from collections import Counter
from itertools import combinations, product
from math import lcm
from operator import itemgetter

if not __debug__:
    raise RuntimeError("Run without -O to enable assertions.")


def weighted_example():
    # Two suffix positions. Their lists depend on the active triple in the
    # unmarked class. The marked class reverses this order of dependence.
    r, R = 8, 13
    s = 5*r//4
    H = r**3-6*r*r+4
    den = lcm(R**2, 2*r**2)
    words = {}

    def add(word, z):
        assert word not in words and all(0 <= digit < 2*r for digit in word)
        words[word] = z

    triples = sorted(product(range(2, s+2), repeat=3),
                     key=lambda x: ((sum(x)-3) % s, x))[:H]
    for triple in triples:
        a, b, c = triple
        offset = a+3*b+7*c
        for i, j in product(range(R), repeat=2):
            u = (offset+i) % (2*r)
            v = (offset+5*u+j) % (2*r)
            add(triple+(u, v), den//R**2)
    parity = [p for p in product(range(2), repeat=3) if sum(p) % 2 == 0]
    forced = Counter()
    suffixes = set()
    for u, j in product(range(r), repeat=2):
        v = (3*u+j) % (2*r)
        suffixes.add((u, v))

        def nonmarker(i, t):
            return 2 + (u*(i+1) + (i+2)*v + t) % (2*r-2)

        for pos, marker in product(range(3), range(2)):
            for a, b in product(range(r), repeat=2):
                if a == b == 0:
                    continue
                triple = [marker]*3
                triple[(pos+1) % 3] = nonmarker((pos+1) % 3, a)
                triple[(pos+2) % 3] = nonmarker((pos+2) % 3, b)
                add(tuple(triple)+(u, v), den//r**2)
                forced[u, v, pos, marker] += 1
        for triple in parity:
            add(triple+(u, v), den//(2*r**2))

    assert len(words) == H*R**2 + (6*r*r-2)*r**2
    assert sum(words.values()) == den*r**3
    count = 0
    for j in range(1, 6):
        peak = 0
        for indices in combinations(range(5), j):
            take = itemgetter(*indices)
            mass = Counter()
            for x, z in words.items():
                mass[take(x)] += z
            count += len(mass)
            peak = max(peak, max(mass.values()))
        assert peak*r**j <= den*r**3
        print(f"{j} fixed labels: peak integer mass {peak}, cap {den*r**3//r**j}")
    assert len(suffixes) == r**2
    print(f"Adaptive two-symbol suffix: {len(words)} rows, {count} positive nonempty prescriptions.")
    # The proof forces the full unit mass on all one-marker rows. Count the
    # remaining possible all-marker slots given those rows, for each suffix.
    total_slots = 0
    for u, v in suffixes:
        best = 0
        for mask in range(16):
            selected = [p for j, p in enumerate(parity) if mask >> j & 1]
            ok = True
            for pos, marker in product(range(3), range(2)):
                used = forced[u, v, pos, marker]
                assert used == r*r-1
                if used + sum(p[pos] == marker for p in selected) > r*r:
                    ok = False
            if ok:
                best = max(best, len(selected))
        assert best == 1
        total_slots += best
    assert total_slots < 2*r**2
    print(f"Uniform slots for all-marker rows: {total_slots}, required {2*r**2}.")


def columns():
    # Every combination of free and pinned relevant entries, including both
    # fields of a pinned entry. Counts are unconditional on old core membership.
    k, M, n, delta = 4, 16, 5, 1
    alphabet = tuple(product(range(n), range(2*M)))
    tests = 0
    for j in range(1, 5):
        old = [u for u in alphabet if (j-1)*delta <= u[1] < 2*M-(j-1)*delta]
        new = [u for u in alphabet if j*delta <= u[1] < 2*M-j*delta]
        for kind in ('start', 'finish', 'move'):
            width = 2 if kind == 'move' else 1

            def encoded(x):
                s, p = x[0]
                if kind == 'start':
                    return 2*M-p
                if kind == 'finish':
                    return 2*M + (p >> s << s) - 1
                return (2*M+p-x[1][1]) if s == 0 else 4*M-1

            for bit in range(k+2):
                zeros = [x for x in product(old, repeat=width) if not (encoded(x) >> bit & 1)]
                targets = [x for x in product(new, repeat=width) if not (encoded(x) >> bit & 1)]
                for mask in range(1 << width):
                    key = lambda x: tuple(u for i, u in enumerate(x) if mask >> i & 1)
                    available = Counter(map(key, zeros))
                    denominator = len(alphabet)**(width-mask.bit_count())
                    for t in set(map(key, targets)):
                        assert available[t]*4*n*M >= delta*denominator
                        tests += 1
    print(f"Core-column conditional zero-bit bounds: {tests} tests.")


def parameters(w):
    ell = (w-1).bit_length()
    k, n = 8*w*ell, 8*w*ell+1
    M, L = 1 << k, 320*n*w*w*ell
    N, e = 1+(w+1)*n, n+w*n*n
    m = ((n+1)*L+e*L*L)*(k+2)
    P = 4*m+N+e+32
    A = 1 << (128*P*P-1).bit_length()
    D = N-w-3
    r = L*M//2
    H = r**3-6*r**2+4
    R = L*M-L*(P+1)*A-L*(M//A)*(N+1)*(2*P+1)
    V = (M//A - (1 << (k//2)))*(A-2*P-1)
    assert 5*r//4+2 <= R <= L*M and 0 < V < M
    # Bernoulli/union bounds on all density factors, avoiding enormous powers.
    assert 10**6*w*(M-V) < M and 10**6*D*(L*M-R) < L*M
    assert 10**6*(r**3-H) < r**3
    assert 10**6*w*A < V
    invtheta = (4*N*L+4)**w
    t = invtheta.bit_length()-2
    assert 1 < t < L//2 and 2**(t+1) <= invtheta < 2**(t+2)
    assert L//2 >= invtheta.bit_length()
    delta = M//P**3
    assert 2*10**6*N*L*m*delta < M and delta*invtheta > 8*n*M
    assert 10**6*2*w*(2*N+1)**w*2**w < M
    print(f"w={w}: t={t}, L/2={L//2}. Each checked asymptotic error below 10^(-6).")


if __name__ == "__main__":
    weighted_example()
    columns()
    for w in (160, 256, 1024):
        parameters(w)
