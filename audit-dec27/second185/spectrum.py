"""Enumerate every cut through the second cost by a recursion on cycle rows."""
from collections import Counter
from functools import lru_cache
from itertools import combinations


@lru_cache(None)
def profiles(d, cap):
    # Fill the square one complete cycle at a time. Pay each transpose
    # edge when its second endpoint is assigned. Ports are still free.
    hist = Counter()
    allbits = (1 << d) - 1
    cycles = []
    for w in range(1 << d):
        rotated = ((w << 1) & allbits) | (w >> (d-1))
        moves = (w ^ rotated).bit_count()
        if moves <= cap:
            cycles.append((w, moves))
    cycles.sort(key=lambda x:x[1])

    @lru_cache(None)
    def choices(i, need, rem):
        out = []
        for w, moves in cycles:
            if moves > rem:
                break
            charge = moves + ((w & ((1 << i)-1)) ^ need).bit_count()
            if charge <= rem:
                out.append((w,charge))
        return out

    rows = []
    def visit(i, size, ports, cost):
        if i == d:
            hist[size,ports,cost] += 1
            return
        need = sum(((w >> i)&1) << j for j,w in enumerate(rows))
        for w, charge in choices(i, need, cap-cost):
            rows.append(w)
            visit(i+1, size+w.bit_count(), ports | (w & (1 << i)), cost+charge)
            rows.pop()
    visit(0,0,0,0)
    return hist


def check(n, edges, d):
    edges = set(edges)
    assert all(0 <= v < w < n for v,w in edges)
    old = Counter()
    for side in combinations(range(n), n//2):
        old[sum((v in side) != (w in side) for v,w in edges)] += 1
    o = min(old)
    cap = 2*o+2
    assert d % 2 == 0 and d >= 2*n and d >= 6
    assert d >= 2*max(sum(v in e for e in edges) for v in range(n))+4
    hist = profiles(d,cap)
    local = []
    for v in range(n):
        # Cycles named by ordered pairs (w,c) in position 2*w+c.
        # Remember only the ports on intercloud links.
        ports = [w for w in range(d//2) if (min(v,w),max(v,w)) in edges]
        keep = sum(3 << (2*w) for w in ports)
        cloud = Counter()
        for (size,mask,cost),a in hist.items():
            charge = cost + sum(((mask >> (2*w))&3) in [1,2]
                                for w in range(d//2) if w not in ports)
            if charge <= cap:
                cloud[size,mask & keep,charge] += a
        local.append(sorted([(cost,size,mask,a) for (size,mask,cost),a in cloud.items()]))
    actual = Counter()
    target = n*d*d//2
    masks = []
    def walk(v, used, cost, ways):
        if v == n:
            if used == target:
                actual[cost] += ways
            return
        for c,size,mask,a in local[v]:
            if c+cost > cap:
                break
            if not used+size <= target <= used+size+(n-v-1)*d*d:
                continue
            extra = sum((((masks[w] >> (2*v)) ^ (mask >> (2*w)))&3).bit_count()
                        for w in range(v) if (w,v) in edges)
            if c+cost+extra <= cap:
                masks.append(mask)
                walk(v+1,used+size,cost+c+extra,ways*a)
                masks.pop()
    walk(0,0,0,1)
    expected = Counter({2*o:old[o], cap:old[o+1]+2*o*(2*o-1)*old[o]})
    assert actual == expected, (actual,expected)
    print('n={} d={} old opt={} old counts={},{} new counts={},{} local profiles={}'.format(
        n,d,o,old[o],old[o+1],actual[2*o],actual[cap],sum(hist.values())), flush=True)


if __name__ == '__main__':
    check(2,[(0,1)],6)
    check(2,[(0,1)],8)
    check(4,[(0,1)],8)
    check(4,[(0,1),(1,2),(2,3)],8)
    check(4,[(0,1),(1,2),(2,3),(0,3)],8)
    check(4,[(0,1),(0,2),(0,3)],10)
    check(4,[(0,1),(1,2),(2,3)],12)
