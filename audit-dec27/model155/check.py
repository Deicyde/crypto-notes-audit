"""A two-table network on the actual four-word input, and exact scale checks.

Every row guard abbreviates a disjoint union of paths, one for every full
outside assignment it accepts. Each path tests each of the twelve outside
bits once. There is no charged query edge in a guard.
"""
from collections import Counter
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def address(z, y):
    return y & 3, (y >> (3 - z)) & 1, y >> 3


def tables(s):
    left = set(s or ())
    out = []
    for z in range(2):
        counts = Counter(address(z, y) for y in left)
        cells = {address(z, y): y for y in left if counts[address(z, y)] == 1}
        out.append(cells)
        left.difference_update(cells.values())
    assert not left
    return out


def make_graph():
    # Group exactly those outside assignments with the same table behavior.
    weights = Counter()
    for xyz in product(range(16), repeat=3):
        row = tuple(sorted(xyz)) if len(set(xyz)) == 3 else None
        weights[row] += 1
    assert sum(weights.values()) == 4096 and len(weights) == 561
    rows = list(weights)
    full = (1 << len(rows)) - 1
    dup = 1 << rows.index(None)
    tab = [tables(s) for s in rows]
    # For each edge store an outside mask and either a literal or no query.
    names, edges = {}, []
    guard_paths = 0

    def idx(v):
        return names.setdefault(v, len(names))

    def lit(u, v, i, bit):
        assert i in range(4) and bit in range(2)
        edges.append((idx(u), idx(v), full, (i, bit)))

    def guard(u, v, mask):
        nonlocal guard_paths
        if mask:
            edges.append((idx(u), idx(v), mask, None))
            guard_paths += sum(weights[s] for k, s in enumerate(rows) if (mask >> k) & 1)

    def start(z, i=0):
        return "test", z, i

    def rev(z, g, beta, ok, q):
        return "in", z, g, beta, ok, q

    guard("src", "yes", dup)
    guard("src", start(0), full ^ dup)
    markers = {}
    for z in range(2):
        for i, tag_bit in product(range(4), range(2)):
            left = ("out", z, i, tag_bit)
            lit(start(z, i), left, i % 2, tag_bit)
            for sigma in range(2):
                val = ("value", left, sigma)
                lit(left, val, i, sigma)
                for p in range(2):
                    leaf = ("leaf", val, p)
                    lit(val, leaf, 3 - z, p)
                    for mu, q in product(range(4), range(2)):
                        if ((mu >> (i % 2)) & 1) != tag_bit:
                            continue
                        matches = 0
                        for k, t in enumerate(tab):
                            y = t[z].get((mu, p, q))
                            if y is not None and (y >> i) & 1 == sigma:
                                matches |= 1 << k
                        beta = mu ^ (1 << (i % 2))
                        guard(leaf, rev(z, i // 2, beta, True, q), matches)
                        guard(leaf, rev(z, i // 2, beta, False, q), full ^ matches)
        for g, beta, ok in product(range(2), range(4), (False, True)):
            root = "root", z, g, beta, ok
            for q in range(2):
                if (z, g, ok, q) == (0, 0, True, 0) and beta in (1, 2):
                    markers[beta] = len(edges)
                lit(rev(z, g, beta, ok, q), root, 3, q)
            for pos in (0, 1):
                i = 2 * g + pos
                mu = beta ^ (1 << pos)
                mid = "guard", root, pos
                # A miss is checked against the tag just like a match.
                nxt = ("yes" if i == 3 else start(z, i+1)) if ok else (
                    "no" if z else start(1))
                lit(root, mid, 0, mu & 1)
                lit(mid, nxt, 1, mu >> 1)
    print("Compressed vertices, edges, query contacts:", len(names), len(edges),
          sum(test is not None for _, _, _, test in edges))
    print("Outside guards expand to", guard_paths, "private paths of 12 contacts each.")
    return names, edges, markers, rows, weights


def all_inputs():
    names, edges, markers, rows, weights = make_graph()
    n, yes, no, src = len(names), names["yes"], names["no"], names["src"]
    hit = miss = 0
    orders = {}
    for y in range(16):
        allowed = [(u, v, mask, e) for e, (u, v, mask, lit) in enumerate(edges)
                   if lit is None or (y >> lit[0]) & 1 == lit[1]]
        for k, row in enumerate(rows):
            adj, degree = [[] for _ in range(n)], [0] * n
            bit = 1 << k
            for u, v, mask, edge_id in allowed:
                if mask & bit:
                    adj[u].append((v, edge_id))
                    degree[v] += 1
            # Include components unreachable from the source in the DAG test.
            queue = [i for i in range(n) if degree[i] == 0]
            paths, prev = [0] * n, [None] * n
            paths[src] = 1
            for u in queue:
                for v, edge_id in adj[u]:
                    paths[v] += paths[u]
                    if paths[u]:
                        prev[v] = (u, edge_id)
                    degree[v] -= 1
                    if degree[v] == 0:
                        queue.append(v)
            assert len(queue) == n
            dup = (row is None or y in row)
            assert (paths[yes], paths[no]) == (int(dup), int(not dup))
            if dup:
                hit += weights[row]
            else:
                miss += weights[row]
            if row == (0, 3, 8) and y in (0, 3):
                trail, v = [], yes
                while v != src:
                    v, e = prev[v]
                    trail.append(e)
                route = trail[::-1]
                orders[y] = [beta for e in route for beta in markers if e == markers[beta]]
    assert (hit, miss) == (21856, 43680)
    print("Every input leaves a DAG. Unique yes and no paths:", hit, miss)
    assert orders == {0: [1, 2], 3: [2, 1]}
    print("Same outside row (0,3,8), order of two shared contacts on the unique yes path:", orders)
    print("Each pair of opposite orders forces a cycle before the trial word is fixed.")


def sizes():
    assert 4 * 255**512 < 256**512
    assert 257**256 < 4 * 256**256
    tested = 0
    for b in [*range(128, 257), 512, 1024]:
        d, t = 2*b, (b+7)//8
        assert d <= 16*t
        assert 16 * sum(comb(d, i) for i in range(1, (d-1)//256+1)) <= 1 << t
        for j in range(b//3+1, b+1):
            a = (j+6-(d-1).bit_length())//2
            c = j+6-t-a
            assert 0 <= min(a, c)
            assert (d << a)**2 <= 64 * (1 << j) * d
            assert (1 << (t+c))**2 <= 512 * (1 << j) * d
            tested += 1
    print("Exact slot constants and near-partner checks pass.", tested, "stage size checks.")


if __name__ == "__main__":
    all_inputs()
    sizes()
