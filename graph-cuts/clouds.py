"""Finite checks of the original cycles, strict rounding, and the modified bipartite lift."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb


def layout(d, twisted):
    h = d//2
    assert 2*h == d and h >= 2
    def colors(i,j):
        if i == j:
            return int(i < h)  # port gets the color missing once in this row
        out = ((j-i) % d < h) or ((j-i) % d == h and i < h)
        return int(not out)
    cycles = []
    for i in range(d):
        if twisted:
            classes = [[j for j in range(d) if colors(i,j) == bit] for bit in (0,1)]
            assert list(map(len,classes)) == [h,h]
            row = [j for pair in zip(*classes) for j in pair]
        else:
            row = list(range(d))
        assert sorted(row) == list(range(d))
        cycles.extend((d*i+j,d*i+k) for j,k in zip(row,row[1:]+row[:1]))
    trans = [(d*i+j,d*j+i) for i,j in combinations(range(d),2)]
    if twisted:
        assert all(colors(*divmod(x,d)) != colors(*divmod(y,d)) for x,y in cycles + trans)
    return cycles + trans


def components(g, gone=()):
    used = set(gone)
    count = 0
    for x in range(len(g)):
        if x not in used:
            count += 1
            used.add(x)
            stack = [x]
            while stack:
                for y in g[stack.pop()]:
                    if y not in used:
                        used.add(y)
                        stack.append(y)
    return count


def make(v, d, inside, links):
    g = [set() for _ in range(v*d*d)]
    def edge(x,y):
        assert x != y and y not in g[x]
        g[x].add(y)
        g[y].add(x)
    for z in range(v):
        for x,y in inside:
            edge(z*d*d+x, z*d*d+y)
    for (z,i),(w,j) in links:
        edge(z*d*d+(d+1)*i,w*d*d+(d+1)*j)
    assert all(len(a) == 3 for a in g)
    return g


def upstream(v, edges, t):
    d = 2*(v+t)
    links = []
    for z in range(v):
        for w in range(v+t):
            if (min(z,w),max(z,w)) in edges:
                if z < w:
                    links.extend([((z,2*w+c),(w,2*z+c)) for c in range(2)])
            else:
                links.append(((z,2*w),(z,2*w+1)))
    return make(v,d,layout(d,False),links), d


def bipartite(g):
    side = {}
    for s in range(len(g)):
        if s in side:
            continue
        side[s] = 0
        stack = [s]
        while stack:
            x = stack.pop()
            for y in g[x]:
                if y in side:
                    if side[y] == side[x]:
                        return False
                else:
                    side[y] = 1 - side[x]
                    stack.append(y)
    return True


def size(g,s):
    return sum(len(g[x] - s) for x in s)


def modified(v, edges, m):
    # m is any multiplier for the structural tests. The gap uses the large value separately.
    bundles = list(edges)*m + [(0,i) for i in range(1,v)]*2
    degree = Counter(x for e in bundles for x in e)
    h = max(degree.values()) + 1
    d = 2*h
    used = Counter()
    links = []
    for z,w in bundles:
        i, j = used[z], used[w]
        used[z] += 1
        used[w] += 1
        links.extend([((z,i),(w,h+j)), ((z,h+i),(w,j))])
    for z in range(v):
        for i in range(used[z],h):
            links.append(((z,i),(z,h+i)))
    g = make(v,d,layout(d,True),links)
    assert bipartite(g)
    for selected in combinations(range(v),v//2):
        x = sum((a in selected) != (b in selected) for a,b in edges)
        side = {i for i in range(len(g)) if i//(d*d) in selected}
        assert 2*len(side) == len(g)
        assert size(g,side) == 2*(m*x+v)
    return g,d


def exhaustive_two(twisted):
    # v=2, D=4. Enumerate every subset of one cloud and compress only by
    # cardinality and port bits, keeping the full internal cost distribution.
    d = 4
    interior = layout(d,twisted)
    states = defaultdict(Counter)
    tight_exception = 0
    for mask in range(1 << 16):
        crossing = sum(((mask >> i) ^ (mask >> j)) & 1 for i,j in interior)
        rows = [(mask >> (4*i)) & 15 for i in range(4)]
        a, b = rows.count(0), rows.count(15)
        r = d - max(a,b)
        assert crossing >= 2*r - (a == b == 1)
        if r:
            assert d*(crossing-r) > (d-2)*r
        tight_exception += (a == b == 1 and crossing == 2*r-1)
        ports = tuple((mask >> (5*i)) & 1 for i in range(4))
        states[mask.bit_count(),ports][crossing] += 1
    assert tight_exception > 0
    print(f"twisted={twisted}: all 65536 subsets, {tight_exception} tight exceptional configurations")
    for old in (0,1):
        # Original labels for two vertices pair ports 0,1 and 2,3. For the
        # bipartite version the pairs are antipodal, one of each color.
        if twisted:
            cross = [((0,0),(1,2)),((0,2),(1,0))]
            within = [((z,1),(z,3)) for z in (0,1)]
            idle = [((z,0),(z,2)) for z in (0,1)]
        else:
            cross = [((0,2),(1,0)),((0,3),(1,1))]
            within = [((0,0),(0,1)),((1,2),(1,3))]
            idle = [((0,2),(0,3)),((1,0),(1,1))]
        links = within + (cross if old else idle)
        g = make(2,4,interior,links)
        assert bipartite(g) == twisted
        if not twisted:
            assert g == upstream(2,{(0,1)} if old else set(),0)[0]
        best_split = 100
        hist = Counter()
        for (n,p1),h1 in states.items():
            for p2 in product((0,1), repeat=4):
                h2 = states.get((16-n,p2))
                if not h2:
                    continue
                p = (p1,p2)
                outside = sum(p[z][i] != p[w][j] for (z,i),(w,j) in links)
                if 0 < n < 16:
                    best_split = min(best_split, min(h1)+min(h2)+outside)
                for x,u in h1.items():
                    for y,w in h2.items():
                        hist[x+y+outside] += u*w
        assert sum(hist.values()) == comb(32,16)
        assert min(hist) == 2*old and hist[min(hist)] == 2 and best_split > 2*old
        print(f"  old edges={old}, {sum(hist.values())} bisections, OPT={min(hist)}, "
              f"optimal sets={hist[min(hist)]}, cheapest split={best_split}")


def arithmetic():
    cases = 0
    for d in range(4,258,2):
        for a in range(d+1):
            for b in range(d-a+1):
                u = d-a-b
                r = u+min(a,b)
                if r:
                    assert d*(2*u+a*b-r) > (d-2)*r
                    cases += 1
    print(f"Strict rounding inequality: {cases} nonwhole triples for even D=4,...,256")
    p, q = 2**89+1, 2**89
    for v in [2,4,8,1000,2**70]:
        m = (p+1)*v
        # Unit integer gap q*old-p*b=1 gives the minimum scaled margin.
        # b=q-1 and old=q satisfy that equality for p=q+1.
        b, old = q-1, q
        assert q*old-p*b == 1
        assert q*2*(m*old+v) - p*2*(m*b+v) == 2*(p*v)
    print("Gap margin at q*old-p*b=1 and M=(p+1)v is exactly 2*p*v after scaling by q")


if __name__ == "__main__":
    arithmetic()
    exhaustive_two(False)
    exhaustive_two(True)
    g,d = upstream(2,set(),10)  # threshold b=2, t=4b+2
    s = set(range(d*d))
    s.remove(1)
    s.add(d*d+1)
    assert len(s)*2 == len(g) and size(g,s) == 6 and 2*size(g,s) < d and size(g,s) <= 8
    assert components(g) == 2 and not bipartite(g)
    print(f"Upstream inverse example v=2,b=2,D={d}, graph order={len(g)}, old costs={{0}}, new cost={size(g,s)}")
    total = 0
    for v,edges,m in [(2,[],1),(2,[(0,1)],2),(4,[],1),(4,[(1,2),(2,3)],2)]:
        graph,d = modified(v,edges,m)
        checked = 0
        for r in range(3):
            for gone in combinations(range(len(graph)),r):
                assert components(graph,gone) == 1
                checked += 1
        total += checked
        print(f"Modified v={v}, E={edges}, M={m}, D={d}, order={len(graph)}, "
              f"{checked} deletion sets, cubic, bipartite and 3-connected")
    print(f"Total deletion sets checked: {total}")
