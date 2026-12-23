"""Point-value rank checks for FirstLayer.md. Python 3.8+, standard library."""
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so that assertions are active.")


def line_equations(p, s, t):
    # A point belongs to the U line indexed by (y,z) and the V line
    # indexed by (x,c) with c=z-xy. Use a single integer per point.
    def loc(x, y, z):
        return (x*p+y)*p+z

    for a, b in product(range(p), repeat=2):
        u_line = [loc(x, a, b) for x in range(p)]
        v_line = [loc(a, y, (b+a*y) % p) for y in range(p)]
        for line, cap in ((u_line, s), (v_line, t)):
            for j in range(p-1-cap):
                yield {i: pow(u, j, p) for u, i in enumerate(line) if u or not j}


def rank(p, rows):
    pivots = {}
    for row in rows:
        while row:
            k = min(row)
            if k not in pivots:
                scale = pow(row[k], -1, p)
                pivots[k] = {i: (scale*a) % p for i, a in row.items()}
                break
            factor = row[k]
            for i, a in pivots[k].items():
                value = (row.get(i, 0) - factor*a) % p
                if value:
                    row[i] = value
                else:
                    row.pop(i, None)
    return len(pivots)


def dim(p, s, t):
    return p**3 - rank(p, line_equations(p, s, t))


def check(p):
    d11 = dim(p, 1, 1)
    assert d11 == (10 if p == 3 else 8)
    d10, d01 = dim(p, 1, 0), dim(p, 0, 1)
    assert d10 == d01 == (4 if p == 2 else 3)
    print(f"p={p}: points={p**3}, rank(1,1)={p**3-d11}, W11={d11}, W10={d10}, W01={d01}")
    if p <= 7:
        left = [dim(p, s, 0) for s in range(p)]
        right = [dim(p, 0, s) for s in range(p)]
        assert left == right == [(s+1)*(s+2)//2 for s in range(p-1)] + [p*p]
        print(f"  W_s0 and W_0s for s=0,...,{p-1}: {left}")


if __name__ == "__main__":
    for prime in (2, 3, 5, 7, 11):
        check(prime)
