#!/usr/bin/env python3
"""Exact finite checks for the OR reduction in Note 209, Corollary 1.3."""
from fractions import Fraction as Q
from math import comb, prod


def g(x):
    return int(not (x & 2)) if x & 1 else int(x != 0)


def law(s):
    q = [Q(1, 4 << j) for j in range(s)]
    miss = prod((1-u)**16 for u in q)
    same = prod(((1-u)**2 + u**2)**16 for u in q)
    return miss, same


def census(s):
    n = (1 << s)-1
    inputs = range(1 << n)
    truth = [sum(g(a & x) << x for x in inputs) for a in inputs]
    desired = (1 << (1 << n)) - 2
    dist = {0: 1}
    denom = 1
    for scale in range(s):
        r = 4 << scale
        multiplicities = [(truth[a], (r-1)**(n-a.bit_count())) for a in inputs]
        for _ in range(16):
            new = {}
            for old, count in dist.items():
                for table, weight in multiplicities:
                    k = table | old
                    new[k] = new.get(k, 0) + weight * count
            dist = new
            denom *= r**n
    assert sum(dist.values()) == denom
    m, h = law(s)
    global_success = Q(dist[desired], denom)
    assert global_success == (1-m)**(n-2)*(1-2*m+2*m*m-h)
    errors = [Q(sum(v for table,v in dist.items() if ((table^desired)>>x)&1),
                denom) for x in inputs]
    assert max(errors) == m
    assert {i for i,e in enumerate(errors) if e == m} == {1 << i for i in range(n)}
    exceptions = sum(v for table,v in dist.items() if table not in {
        sum(int(x & mask != 0) << x for x in inputs) for mask in inputs})
    assert Q(exceptions, denom) == h-m*m
    print("bits", n, "masks", 16*s, "weighted truth tables", len(dist),
          "pointwise and simultaneous formulas exact")


def gates(n, rows):
    checked = cubes = 0
    for code in range(1 << (n*rows)):
        masks = [(code >> (n*j)) & ((1 << n)-1) for j in range(rows)]
        signatures = [sum(((a >> i) & 1) << j for j,a in enumerate(masks))
                      for i in range(n)]
        u = sum(1 << i for i,c in enumerate(signatures) if c)
        off = sum(1 << i for i,c in enumerate(signatures) if c & ~signatures[0])
        exceptional = signatures[0] == signatures[1] != 0
        private = [j for j in range(rows) if (1 << j) in signatures]
        for b in range(1 << len(private)):
            x = sum(1 << signatures.index(1 << j)
                    for i,j in enumerate(private) if (b >> i) & 1)
            assert [g(a & x) for a in masks] == [
                int(j in private and (b >> private.index(j)) & 1) for j in range(rows)]
            cubes += 1
        for x in range(1 << n):
            predicted = (not x & 2 or bool(x & off)) if exceptional and x & 1 else bool(x & u)
            assert any(g(a & x) for a in masks) == predicted
            checked += 1
    print("mask families", 1 << (n*rows), "input checks", checked,
          "private-coordinate outputs", cubes)


def simultaneous(s):
    # Directed integer rounding to absolute precision 10^-110, at each multiplication.
    unit = 10**110
    def floor(x):
        return x.numerator // x.denominator
    def interval(x):
        return floor(x * unit), -floor(-x * unit)
    def mul(a, b):
        return (a[0]*b[0]//unit, (a[1]*b[1]+unit-1)//unit)
    m,h = law(s)
    n = (1 << s)-1
    out = interval(1-2*m+2*m*m-h)
    base = interval(1-m)
    k = n-2
    while k:
        if k & 1:
            out = mul(out, base)
        k >>= 1
        base = mul(base, base)
    assert Q(1533740,10**10) < m < Q(1533741,10**10)
    assert 14112*10**36 < out[0] <= out[1] < 14113*10**36
    print("bits", n, "masks", 16*s, "pointwise error in (0.0001533740,0.0001533741)")
    print("simultaneous success in (1.4112e-70,1.4113e-70)")


def amplification():
    for t in range(1, 65):
        voters = 18*t
        worst = Q(sum(comb(voters,k)*2**k for k in range(9*t+1)), 3**voters)
        assert worst <= Q(8, 9)**(9*t) < Q(1, 2**t)
    print("exact strict-majority error bound through 1152 voters")


if __name__ == "__main__":
    census(2)
    census(3)
    gates(4, 4)
    simultaneous(20)
    amplification()
