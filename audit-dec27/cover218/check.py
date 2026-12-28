"""Finite checks with exact integer arithmetic, including vertex-incidence multisets."""
from itertools import combinations_with_replacement


def rank(rows):
    """Integer elimination over the rationals."""
    if not rows:
        return 0
    mat = [list(row) for row in rows]
    r = 0
    for i in range(len(mat[0])):
        pivot = next((j for j in range(r, len(mat)) if mat[j][i]), None)
        if pivot is None:
            continue
        mat[r], mat[pivot] = mat[pivot], mat[r]
        for j in range(r + 1, len(mat)):
            a, b = mat[r][i], mat[j][i]
            if b:
                mat[j] = [a * x - b * y for x, y in zip(mat[j], mat[r])]
        r += 1
    return r


def all_traces(n):
    """All equation/cube intersections, including true and false constants."""
    pts = [tuple((x >> i) & 1 for i in range(n)) + (1,) for x in range(1 << n)]
    for s in range(1 << len(pts)):
        rows = [p for x, p in enumerate(pts) if (s >> x) & 1]
        r = rank(rows)
        if all(rank(rows + [p]) > r for x, p in enumerate(pts) if not (s >> x) & 1):
            yield s


def support(n, trace):
    # Empty traces are represented by the false constant. They never help cover a face.
    return sum(1 << i for i in range(n)
               if any((trace >> x) & 1 and not (trace >> (x ^ (1 << i))) & 1
                      for x in range(1 << n)))


def owners(n, rows):
    return [sum(1 << j for j, s in enumerate(rows) if (s >> x) & 1)
            for x in range(1 << n)]


def free_sets(n, own, active):
    """Compare common owners on faces with the subcover of rows ignoring those axes."""
    free = set()
    for f in range(1 << n):
        common = {}
        for x, bits in enumerate(own):
            k = x & ~f
            common[k] = common.get(k, bits) & bits
        all_faces = all(common.values())
        allowed = sum(1 << i for i, a in enumerate(active) if not a & f)
        assert all_faces == all(bits & allowed for bits in own)
        if all_faces:
            free.add(f)
    return free


def exhaustive(n):
    traces = list(all_traces(n))
    active = {s: support(n, s) for s in traces}
    threshold = (n + 1) // 2 + 1
    families = covers = accepted = 0
    for m in range(threshold + 1):
        for rows in combinations_with_replacement(traces, m):
            families += 1
            own = owners(n, rows)
            if not all(own):
                continue
            covers += 1
            uses = [active[t] for t in rows]
            free = free_sets(n, own, uses)
            passed = all(1 << i not in free for i in range(n))
            private = all(1 << j in own for j in range(m))
            used = all(any(a & (1 << i) for a in uses) for i in range(n))
            essential = private and used and all(uses)
            if n == 0:
                assert passed and not essential
            else:
                assert passed == essential
                if passed:
                    assert m == threshold
            accepted += passed
    assert accepted
    print(f'n={n} traces={len(traces)} multisets={families} covers={covers} incidence={accepted}')


def equation(n, normal, rhs):
    assert len(normal) == n and any(normal)
    return sum(1 << x for x in range(1 << n)
               if sum(a * ((x >> i) & 1) for i, a in enumerate(normal)) == rhs)


def sharp(n):
    m = (n + 1) // 2
    r = m - 2
    k = n - 2 * r
    rows = [equation(n, [0] * (2 * i) + [1, -1] + [0] * (n - 2 * i - 2), 0)
            for i in range(r)]
    rows += [equation(n, [1] * (2 * r) + [0] * k, r),
             equation(n, [0] * (2 * r) + [1] * k, 0)]
    own = owners(n, rows)
    active = [support(n, t) for t in rows]
    assert all(own) and len(rows) == m and all(active)
    assert all(any(a & (1 << i) for a in active) for i in range(n))
    assert all(1 << j in own for j in range(m - 1)) and (1 << (m - 1)) not in own
    free = free_sets(n, own, active)
    assert free == {i << (2 * r) for i in range(1 << k)}
    print(f'n={n} m={m} largest simultaneous omission={k} free sets={len(free)}')


def boundaries():
    n = 2
    rows = [equation(n, a, b) for a, b in [([1, -1], 0), ([1, 1], 1), ([1, 1], 0)]]
    own = owners(n, rows)
    assert free_sets(n, own, [support(n, t) for t in rows]) == {0}
    assert 4 not in own
    print('n=2 m=3: every direction forced but row 3 redundant')
    n = 9
    rows = [equation(n, [0] * i + [1] + [0] * (n - 1 - i), c)
            for i in (0, 1) for c in (0, 1)]
    rows += [equation(n, [0, 0] + [1] * 7, 0)]
    own = owners(n, rows)
    free = free_sets(n, own, [support(n, t) for t in rows])
    assert all(1 << i in free for i in range(n)) and (1 << n) - 1 not in free
    print('n=9 m=5: every direction individually optional but all nine together impossible')


if __name__ == '__main__':
    for n in range(4):
        exhaustive(n)
    for n in range(5, 11):
        sharp(n)
    boundaries()
