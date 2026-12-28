"""Exact dimension, local interpolation and query-law tests. Standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Use assertions")


def field(q):
    mod = {4: 0b111, 8: 0b1011}.get(q)

    def mul(a, b):
        if not mod:
            return a*b % q
        z = 0
        while b:
            if b & 1:
                z ^= a
            a <<= 1
            if a & q:
                a ^= mod
            b >>= 1
        return z

    add = [[i ^ j if mod else (i+j) % q for j in range(q)] for i in range(q)]
    times = [[mul(i, j) for j in range(q)] for i in range(q)]
    inv = [None] + [row.index(1) for row in times[1:]]
    neg = [row.index(0) for row in add]
    assert all(sorted(row) == list(range(q)) for row in times[1:])
    return add, times, inv, neg


def rank(q, rows):
    plus, times, inv, neg = field(q)
    basis = {}
    for row in rows:
        for j in range(len(row)):
            c = row[j]
            if not c:
                continue
            if j not in basis:
                basis[j] = [times[x][inv[c]] for x in row]
                break
            row = [plus[x][times[neg[c]][y]] for x, y in zip(row, basis[j])]
    return len(basis)


def verify(q, r):
    binary = q == 2
    alphabet = 4 if binary else q
    F = range(alphabet)
    plus, times, inv, neg = field(alphabet)

    def normalize(v):
        scale = next(i for i in v if i)
        return tuple(times[x][inv[scale]] for x in v), scale

    if binary:
        points = list(product(F, repeat=r))
        k, n, size = r*(r-1), 4**r, 3

        def generator(x):
            values = [times[a][times[x[i]][x[j]]]
                      for i, j in combinations(range(r), 2) for a in (1, 2)]
            return [plus[t][times[t][t]] for t in values]
    else:
        points = [v for v in product(F, repeat=r+1) if any(v) and normalize(v)[1] == 1]
        k, n, size = comb(r+2, 2), (q**(r+1)-1)//(q-1), q

        def generator(x):
            return [times[x[i]][x[j]] for i in range(r+1) for j in range(i, r+1)]

    column = {x: generator(x) for x in points}
    assert len(column) == n and rank(q, column.values()) == k
    total = 0
    for target in points:
        todo = set(points) - {target}
        actual = Counter()
        support = set()
        slots = [[target] for _ in range(3)]
        actual[(target,)*3] = 1
        incidences = Counter()
        while todo:
            v = min(todo)
            if binary:
                d = tuple(a ^ b for a, b in zip(v, target))
                line = [tuple(a ^ times[t][b] for a, b in zip(target, d)) for t in F if t]
                assert all((a ^ b ^ c) == z for z, a, b, c in
                           zip(column[target], *(column[w] for w in line)))
            else:
                # y+t*x represents a point with a normalizing factor sigma.
                # The leading coefficient in t gives the target symbol at x.
                data = [normalize(tuple(plus[a][times[b][t]] for a, b in zip(v, target))) for t in F]
                line = [w for w, _ in data]
                for a, b, c in combinations(F, 3):
                    weighted = []
                    for t, u, z in [(a,b,c), (b,c,a), (c,a,b)]:
                        w, sigma = data[t]
                        den = times[plus[t][neg[u]]][plus[t][neg[z]]]
                        coeff = times[times[sigma][sigma]][inv[den]]
                        assert coeff != 0
                        weighted.append([times[coeff][v] for v in column[w]])
                    assert [plus[plus[x][y]][z] for x, y, z in zip(*weighted)] == column[target]
            assert len(set(line)) == size and set(line) <= todo
            todo.difference_update(line)
            for triple in combinations(line, 3):
                support.add(tuple(sorted(triple)))
                incidences.update(triple)
            for j in range(size):
                triple = [line[(j+h) % size] for h in range(3)]
                for slot, a in zip(slots, triple):
                    slot.append(a)
                actual[tuple(sorted(triple))] += 1
        m = len(support)
        total += m
        assert m*size == (n-1)*comb(size, 3)
        assert all(sorted(slot) == points for slot in slots)
        assert all(Q(incidences[v], m) == Q(3, n-1) for v in points if v != target)
        overlap = sum(min(Q(actual[t], n), Q(1, m)) for t in support if t in actual)
        assert overlap == min(Q(n-1, n), Q(n-1, m))
        assert 3*Q(n//10, n-1) <= Q(13, 40) < Q(1, 3)
    print("q", q, "r", r, "length", n, "rank", k, "tuples", total,
          "min TV", 1-overlap, "one-error failure", Q(3, n-1), "vs", Q(3, n))
    return total


print("tuples count target and unordered triple")
count = sum(verify(q, r) for q, r in [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3),
                                      (4, 2), (5, 2), (7, 2), (8, 2), (11, 2)])
print("total", count)


def large_plane():
    # Target (0,0,1). Each line has finite points y+t*(0,0,1)
    # with y=(1,v,0) or (0,1,0), already in normalized coordinates.
    q = 101
    n = q*q+q+1
    m = n//10
    inv = [None]+[pow(x, -1, q) for x in range(1, q)]
    hits, misses = 0, 0
    for amount, copies in ((11, 10), (10, 92)):
        error = {3*j for j in range(amount)}

        def wrong(a, b, c):
            val = sum(inv[(t-u)*(t-v) % q] for t, u, v in
                      ((a,b,c), (b,c,a), (c,a,b)) if t in error)
            return val % q != 0

        cyclic = sum(wrong(t, (t+1) % q, (t+2) % q) for t in range(q))
        printed = sum(wrong(*T) for T in combinations(range(q), 3))
        assert cyclic == 3*amount
        hits += copies*cyclic
        misses += copies*printed
    p, c = Q(misses, (q+1)*comb(q, 3)), Q(hits, n)
    assert c == Q(3*m, n) and p + Q(1, 50) < c < Q(1, 3)
    print("q", q, "length", n, "errors", m, "printed failure", p, "cyclic failure", c, "gap", c-p)


large_plane()
