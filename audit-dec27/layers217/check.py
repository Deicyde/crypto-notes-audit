"""Independent finite tests. No theorem prover or optimization solver required."""
from itertools import combinations_with_replacement, product


def signs(n):
    p, q = (n+1)//2, n//2
    counts = assignments = 0
    minima = [n+1]*(n+1)
    for a in range(n+1):
        for b in range(n-a+1):
            c = n-a-b
            # Enumerate the possible distributions in the p rising slots.
            needed = max(c + a-pos + neg
                         for pos in range(a+1) for neg in range(b+1)
                         if 0 <= p-pos-neg <= c)
            assert needed == c+min(a,q)+min(b,p)
            for r in range(c+1):
                minima[r] = min(minima[r], needed)
            counts += 1
            for u, v, w in product(range(a+1), range(b+1), range(c+1)):
                s = u+v+w
                direct = u-v
                if a >= q:
                    score = direct + 2*v + w - 2*sum(s >= k for k in range(2,n+1,2))
                    cut, used = 1, b+c+q
                elif b >= p:
                    score = direct - 2*u - w + 2*sum(s >= k for k in range(1,n+1,2))
                    cut, used = 1, a+c+p
                else:
                    score = direct + (2*n+2)*sum((-1)**(k-1)*(s >= k)
                                                for k in range(1,n+1))
                    cut, used = n+1, n
                assert used == needed and (score >= cut) == (s%2 == 1)
                assignments += 1
    assert minima == [q+min(r,p) for r in range(n+1)]
    # Each missing variable uses its own identity gate.
    for r in range(n+1):
        for x in product((0,1), repeat=n):
            score = sum(x[r:]) + sum(x[:r]) - 2*sum(sum(x) >= k for k in range(2,n+1,2))
            assert score == sum(x)%2
        assert n*q + r + (n-r) + q+r == n*(q+1)+q+r
    print(f"n={n} sign distributions={counts} weight triples={assignments} "
          f"min bottom gates by missing bits={minima}")


def monotone(n):
    # Split into lower and upper faces, as in v1-audit/217/layers.py.
    if n == 0:
        return [0,1]
    prev = monotone(n-1)
    return [lo | (hi << (1 << (n-1))) for lo in prev for hi in prev
            if lo & ~hi == 0]


def endpoint_test():
    # For n=4, direction i is the highest bit. One signed summand can
    # contribute the required sign at a vertex or on an oriented edge.
    functions = monotone(4)
    masks = sorted({(f >> 8) ^ (f & 255) for f in functions} - {0})
    edges = [(x, x|j) for x in range(8) for j in (1,2,4) if not x & j]
    conditions = 8 + len(edges)
    candidates = []
    for mask, sign in product(masks, (-1,1)):
        val = [sign*((mask >> x) & 1) for x in range(8)]
        good = [v * (-1)**x.bit_count() > 0 for x, v in enumerate(val)]
        good += [(val[y]-val[x]) * (-1)**y.bit_count() > 0 for x, y in edges]
        cover = sum(int(hit)<<k for k,hit in enumerate(good))
        start = sign > 0 and all(val[x] for x in (0,1,2,4))
        end = sign < 0 and all(val[x] for x in (7,6,5,3))
        candidates.append((cover, start, end))
    assert len(functions) == 168 and conditions == 20
    total = surviving = 0
    for g,h,k in combinations_with_replacement(candidates,3):
        total += 1
        if g[0] | h[0] | k[0] == (1<<conditions)-1:
            surviving += 1
            assert g[1] or g[2] or h[1] or h[2] or k[1] or k[2]
    assert surviving > 0
    print(f"n=4 monotone functions={len(functions)} nonempty derivative masks={len(masks)} "
          f"signed triples={total} necessary-test survivors={surviving} "
          "survivors without a private endpoint=0")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for n in range(4,11):
        signs(n)
    endpoint_test()
