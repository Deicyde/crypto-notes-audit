"""Integer checks of the two-terminal threshold. No external libraries."""
from itertools import combinations
from collections import Counter


def partitions(n, least=1):
    if n == 0:
        yield ()
    for a in range(least, n + 1):
        for t in partitions(n - a, a):
            yield (a,) + t


def tournament(score):
    # Pop a lowest scorer. It beats the other low scorers and loses to the rest.
    left = sorted((s, i) for i, s in enumerate(score))
    edges = []
    while left:
        s, x = left.pop(0)
        assert 0 <= s <= len(left)
        edges.extend((x, y) for _, y in left[:s])
        edges.extend((y, x) for _, y in left[s:])
        left = sorted(left[:s] + [(t-1, y) for t, y in left[s:]])
    assert len({tuple(sorted(e)) for e in edges}) == len(score)*(len(score)-1)//2
    wins = Counter(u for u, _ in edges)
    assert all(wins[v] == s for v, s in enumerate(score))
    return edges


def scores(k):
    m = 2*k+1
    count = 0
    for s in range(1, 2*k+1):
        z = [m, -m]*(2*k-s) + [1, -1]*s
        tournament([(4*k-1 + x)//2 for x in z])
        count += 1
    for a in partitions(k):
        tournament([k-x for x in a] + [k]*(2*k-len(a)))
        count += 1
    for p in partitions(m):
        if len(p) >= k+3:
            tournament([k-1+x for x in p] + [k-1]*(m-len(p)))
            count += 1
    return count


def profiles(k):
    # Include zero active vertices. Every larger i has all residues in the
    # case with a second representative, with the same port placement proof.
    m = 2*k+1
    count = 0
    for u in range(4*k+1):
        for parts in partitions(u, 2):
            c = min(k, sum(x//2 for x in parts))
            for i in range(m+1):
                d = 2*k+i
                if k >= 2*i+3 or 4*k-u > d:
                    continue
                count += 1
                if c == k:
                    continue
                b = k-c
                assert u <= 3*c and 4*k-u >= max(2*b, k+3)
                assert b <= i
                assert {x % m for x in range(b,d-b+1)} | set(range(i)) == set(range(m))
                assert all(0 <= a <= d-m for a in range(i))
    return count


def direct(k, i, extra, ports):
    # extra is a list of cyclically oriented edges. Look at every bisection
    # and explicitly construct every terminal residue.
    n, m, d = 4*k, 2*k+1, 2*k+i
    V = set(range(n))
    assert len(ports) == d and min(Counter(ports).get(x,0)*2 +
        sum(x in e for e in extra) for x in V) >= 2
    def directed(A):
        return [e for e in extra if e[0] not in A and e[1] in A]
    best, cut = max((len(directed(S)), S) for S in combinations(range(n), 2*k))
    A, B = set(cut), V-set(cut)
    c = min(best,k)
    b = k-c
    if b:
        # Find the needed cut even if a first maximum used all ports on one side.
        A = next(set(S) for S in combinations(range(n), 2*k) if
                 len(directed(S)) >= c and b <= sum(x in S for x in ports) <= d-b)
        B = V-A
    def complete(block, scores):
        nodes = sorted(block)
        return [(nodes[x],nodes[y]) for x,y in tournament([scores[v] for v in nodes])]
    def realize(a):
        entry, exit = n, n+1
        edges = []
        if a < b:
            # Select m legs with many distinct intermediate vertices.
            slots = list(dict.fromkeys(ports))
            chosen = [ports.index(v) for v in slots][:m]
            chosen += [j for j in range(d) if j not in chosen][:m-len(chosen)]
            p = Counter(ports[j] for j in chosen)
            assert max(p.values()) <= k+1
            neg = sorted(p) + sorted(V-set(p))[:m-len(p)]
            pos = sorted(V-set(neg))
            edges += extra + [(v,u) for v in pos for u in neg]
            edges += complete(neg,{v:k-1+p[v] for v in neg})
            edges += complete(pos,{v:k-1 for v in pos})
            l = set(sorted(set(range(d))-set(chosen))[:a])
            r = l | set(chosen)
        else:
            rev = Counter(directed(A)[:c])
            change = Counter()
            for x,y in extra:
                if rev[x,y]:
                    rev[x,y] -= 1
                    change[x] += 1
                    change[y] += 1
                    edges.append((y,x))
                else:
                    edges.append((x,y))
            l = {j for j,v in list(filter(lambda z:z[1] in A,enumerate(ports)))[:b]}
            r = {j for j,v in list(filter(lambda z:z[1] in B,enumerate(ports)))[:b]}
            for j in l | r:
                change[ports[j]] += 1
            reverse = set(sorted(set(range(d))-l-r)[:a-b])
            l, r = l|reverse, r|reverse
            edges += [(v,u) for v in A for u in B]
            edges += complete(A,{v:k-change[v] for v in A})
            edges += complete(B,{v:k-1+change[v] for v in B})
        for j,v in enumerate(ports):
            edges += [(v,entry) if j in l else (entry,v), (exit,v) if j in r else (v,exit)]
        actual = Counter(tuple(sorted(e)) for e in edges)
        expected = Counter(combinations(range(n),2))
        expected.update(tuple(sorted(e)) for e in extra)
        expected.update((v,t) for v in ports for t in (entry,exit))
        assert actual == expected
        out = Counter(x for x,_ in edges)
        out.subtract(y for _,y in edges)
        assert all(out[x] % m == 0 for x in V)
        assert (out[entry]+out[exit]) % m == 0
        assert out[entry] == d-2*a
        return out[entry] % m
    assert {realize(a) for a in range(m)} == set(range(m))
    print('k', k, 'd', d, 'distinct ports', len(set(ports)), 'largest extra bisection', 2*best,
          'realized', m, 'terminal residues')


def triangles(q):
    return [(3*x+j, 3*x+(j+1)%3) for x in range(q) for j in range(3)]


for k in range(1, 9):
    print('k',k,'score lists',scores(k),'feasible even-degree profiles',profiles(k))
for k,i in [(1,0),(2,0),(3,1),(4,1),(5,2),(6,2)]:
    q = (2*k-i+2)//3
    # Use the smallest triangle cover at the borderline where the proof cannot block.
    direct(k,i,triangles(q),list(range(2*k-i,4*k)))
for k in (3,4):
    direct(k,1,triangles(k-1),list(range(3*(k-1),4*k)) + [4*k-1]*(k-2))
    direct(k,1,[(j, (j+1)%(4*k)) for j in range(4*k)], [0]*(2*k+1))
for i in range(32):
    k = 2*i+3
    d, q = 2*k+i, k-i-1
    assert 3*q + d == 4*k and d <= 4*k and q+i < k
    assert [a for a in range(d+1) if (2*(a-i))%(2*k+1)==0] == [i]
print('first obstructed k checked for i = 0 through 31')
