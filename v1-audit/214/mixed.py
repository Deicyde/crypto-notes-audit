"""Independently test the last step of Note 214 by differentiating Laurent polynomials."""
from collections import Counter
from itertools import combinations, product
from math import comb


def supports(row):
    return {i for i, a in enumerate(row) if a}


def multiply(p, row):
    q = Counter()
    for a, v in p.items():
        for i in supports(row):
            b = a[:i] + (a[i]+1,) + a[i+1:]
            q[b] += row[i]*v
    return {a: v for a, v in q.items() if v}


def derivative(p, i):
    return {a[:i]+(a[i]-1,)+a[i+1:]: a[i]*v for a, v in p.items() if a[i]}


def check(p, c):
    good = {a for a in p if all(x <= y for x, y in zip(a, c))}
    terms = {tuple(x-y-1 for x, y in zip(a, c)): v for a, v in p.items()}
    m = tuple(max(0, max(a[i] for a in p)-y) for i, y in enumerate(c))
    for i, d in enumerate(m):
        for _ in range(d):
            terms = derivative(terms, i)
    recovered = {tuple(x+y+1+z for x, y, z in zip(a, c, m)) for a in terms}
    assert recovered == good
    return len(good)


def run():
    # Up to overall sign these are the four nonzero rows on two variables.
    choices = ((1, 0), (0, 1), (1, 1), (1, -1))
    inputs = bases = kept = discarded = protected = zero = slack = partial = 0
    for rows in product(choices, repeat=2):
        for b in product(range(1, 4), repeat=2):
            polys = []
            for size in range(3):
                for J in combinations(range(2), size):
                    for I in combinations(range(2), size):
                        if size == 1 and not rows[J[0]][I[0]]:
                            continue
                        if size == 2 and rows[0][0]*rows[1][1] == rows[1][0]*rows[0][1]:
                            continue
                        p = {tuple(int(i in I) for i in range(2)): 1}
                        for j in range(2):
                            for _ in range(b[j] - int(j in J)):
                                p = multiply(p, rows[j])
                        polys.append((J, p))
            for c in product(range(5), repeat=2):
                if any(sum(b[j] for j in J) > sum(c[i] for i in set().union(
                        *(supports(rows[j]) for j in J))) for J in [(0,), (1,), (0, 1)]):
                    continue
                inputs += 1
                zero += 0 in c
                slack += sum(c) > sum(b)
                possible = []
                for J, p in polys:
                    bases += 1
                    k = check(p, c)
                    if k:
                        kept += 1
                        partial += k < len(p)
                        possible.append(J)
                    else:
                        discarded += 1
                for j in range(2):
                    assert any(j not in J for J in possible)
                    protected += 1
    print("admissible", inputs, "including zero capacity", zero, "strict total slack", slack)
    print("basis fractions", bases, "kept", kept, "discarded", discarded)
    print("kept with some terms removed", partial, "protected choices", protected)
    # Different degrees can occur in the stronger polynomial statement.
    for n in range(1, 8):
        p = {(i, j): (-1)**j * comb(n, i)*comb(n-i, j)
             for i in range(n+1) for j in range(n+1-i)}
        for c in product(range(n+1), repeat=2):
            check(p, c)
    print("inhomogeneous tests", sum((n+1)**2 for n in range(1, 8)))


if __name__ == "__main__":
    run()
