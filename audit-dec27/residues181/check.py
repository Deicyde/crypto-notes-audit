"""Generate the actual graphs, check the short orbits, and run the pinned example code."""
from pathlib import Path
from itertools import product
import importlib.util
import sys

if not __debug__:
    raise SystemExit("Run without -O")
source = Path(sys.argv[1]) / "notes/000181-shift-conjugacy-decidable/code/obstruction.py"
spec = importlib.util.spec_from_file_location("upstream", source)
up = importlib.util.module_from_spec(spec)
spec.loader.exec_module(up)

def graph(r):
    M = 4*r-2
    adj = [[]]
    def fresh(n):
        v = len(adj)
        adj.extend([] for _ in range(n))
        return list(range(v, v+n))
    def connect(path):
        for a, b in zip(path, path[1:]):
            assert b not in adj[a]
            adj[a].append(b)
    def island(k):
        chain = fresh(k)
        connect(chain + [chain[0]])
        left, right = fresh(M), fresh(M)
        connect([0]+left+[chain[0]]+right+[0])
        return chain+left+right
    twins = {k: (island(k), island(k)) for k in range(1, M+1) if k % 4 != 2}
    for k in range(M+1, 2*M+2):
        connect([0]+fresh(k-1)+[0])
    return M, adj, twins

def counts(adj, bound):
    # Trace of powers by sparse path counting. The repeat of a primitive
    # d-cycle contributes d starting positions at each multiple of d.
    traces = [0]*(bound+1)
    for v in range(len(adj)):
        cur = {v: 1}
        for k in range(1, bound+1):
            nxt = {}
            for i, n in cur.items():
                for j in adj[i]:
                    nxt[j] = nxt.get(j, 0) + n
            traces[k] += nxt.get(v, 0)
            cur = nxt
    o = [0]*(bound+1)
    for k in range(1, bound+1):
        rem = traces[k] - sum(d*o[d] for d in range(1,k) if k%d == 0)
        assert rem >= 0 and rem%k == 0
        o[k] = rem//k
    return o

def permutation(adj, twins, bits):
    n = len(adj)
    p = list(range(n))
    for i, bit in enumerate(bits):
        if bit:
            for u,v in zip(*twins[2*i+1]):
                p[u],p[v] = v,u
    assert all(p[p[i]] == i and sorted(p[j] for j in adj[i]) == sorted(adj[p[i]]) for i in range(n))
    return p

for r in (1,2,3,5):
    M, adj, twins = graph(r)
    o = counts(adj, 3*(M+1))
    missing = [k for k in range(1,len(o)) if not o[k]]
    assert missing == list(range(2,M+1,4))
    assert all(o[k] == 2 for k in twins)
    print(f"r={r} vertices={len(adj)} through={len(o)-1} missing={missing}")
    for bits in product((0,1), repeat=r):
        p = permutation(adj, twins, bits)
        if r <= 2:
            # P is involutive. S = P A uses only a permutation of the rows.
            R = [[int(j == u) for j in range(len(p))] for u in p]
            S = [[int(j in adj[u]) for j in range(len(p))] for u in p]
            vals = [up.sgc(R,S,k) for k in missing]
            assert vals == [bit*(2*i+1) for i,bit in enumerate(bits)]
            assert up.vanishes(R,S,o[:M+1])
            print(f"  swaps={bits} upstream step={vals} class=0")

def parity_vectors(o):
    missing = [m for m in range(1,len(o)) if o[m] == 0]
    vec = {0}
    tips = []
    for m in missing:
        a = m
        while a%2 == 0:
            a //= 2
            if o[a] >= 2:
                break
        tips.append(a if o[a] >= 2 else 0)
    for k in range(1,len(o)):
        if o[k] >= 2:
            mask = sum(1<<i for i,m in enumerate(missing) if up.half_turn(k,m))
            vec |= {x ^ mask for x in vec}
    assert len(vec) == 2**len(set(tips)-{0})
    # The possible vectors already have the proposed cardinality. Check containment.
    for x in vec:
        choice = {0: 0}
        for i,a in enumerate(tips):
            bit = x>>i & 1
            assert choice.setdefault(a,bit) == bit
    return len(vec)

total = sum(parity_vectors([0]+list(o)) for o in product(range(3),repeat=10))
print(f"all {3**10} profiles through 10 checked against upstream half_turn, {total} reachable masks")
