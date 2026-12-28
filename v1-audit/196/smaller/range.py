"""Exact checks for Range.md. Standard library only."""
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import comb, factorial, perm, prod


def affine_data(d):
    n = 2**d
    order = n * prod(n - 2**j for j in range(d))
    index, rem = divmod(factorial(n), order)
    assert rem == 0 and index >= 4
    print("affine", n, "order", order, "index", index,
          "minimum C when four points qualify", n*(index-2))
    return order


def bases(k, images):
    if k == 0:
        yield images
        return
    for v in range(16):
        if v not in images:
            yield from bases(k-1, images + tuple(x ^ v for x in images))


def affine_test():
    # Burnside's count from fixed points, with no plane classification.
    hist = Counter()
    order = affine_data(4)
    for linear in bases(4, (0,)):
        assert sum(x > y for i, x in enumerate(linear) for y in linear[i+1:]) % 2 == 0
        delta = Counter(i ^ x for i, x in enumerate(linear))
        for shift in range(16):
            hist[delta[shift]] += 1
    assert sum(hist.values()) == order
    scores = [sum(count * perm(f,t) for f,count in hist.items()) for t in range(6)]
    assert scores == [order * x for x in (1,1,1,1,2,6)]
    print("fixed points", sorted(hist.items()), "scores", [s//order for s in scores])
    affine_data(5)


def direct():
    # Actual tuple transitions and integer convolutions on S_6, q = 1/2.
    G = list(permutations(range(6)))
    idx = {g:i for i,g in enumerate(G)}
    N = len(G)
    split = [frozenset((0,1,2)), frozenset((0,1,3)), frozenset((0,2,4))]
    blocks = [[g for g in G if all(g[i] in S for i in S)] for S in split]
    sign = [(-1)**sum(x > y for i,x in enumerate(g) for y in g[i+1:]) for g in G]
    for H in blocks:
        assert len(H) == 36
        weights = [1 + 20*(g in H) for g in G]
        assert sum(weights) == 2*N
        score = 0
        for a,b in permutations(range(6),2):
            rows = Counter()
            for g,w in zip(G,weights):
                rows[g[a],g[b]] += w
            score += sum(x*x for x in rows.values())
        assert Fraction(score,(2*N)**2) == Fraction(7,4)
    multiplication = [[[idx[tuple(g[x] for x in h)] for h in H] for g in G] for H in blocks]
    for fixed in (True, False):
        w = [1] + [0]*(N-1)
        observed = []
        for j in range(7):
            # The uniform part sends each input to every output exactly once.
            v = [sum(w)]*N
            for x,row in zip(w,multiplication[0 if fixed else j%3]):
                for i in row:
                    v[i] += 20*x
            w = v
            assert sum(w) == (2*N)**(j+1) and sum(x*s for x,s in zip(w,sign)) == 0
            error = Fraction(max(abs(N*x - sum(w)) for x in w), sum(w))
            assert error <= Fraction(19,2**(j+1))
            if fixed:
                assert error == Fraction(19,2**(j+1))
            observed.append(str(error))
        print("S6", "same split" if fixed else "rotating splits", "errors", *observed)


def bounds():
    for n in range(3,1001):
        t = n//3
        I = comb(n,n//2)
        assert n**2 * (I-1)**2 <= 45**2 * (2**t-1)**7
        assert (n**2 * (I-1)**2 == 45**2 * (2**t-1)**7) == (n == 5)
    print("seven factors, maximum n times error through 1000 is 45 at n=5")
    for m in (1,4,16,64,256,1024,4096):
        n = 6*m
        I = comb(n,n//2)
        assert 12*m*I**2 >= 4**n
        assert n*(I-1) > (1 << n)
        lo = n*(I-1) >> n
        print("six factors, n", n, "floor(n times error)", lo)


if __name__ == "__main__":
    affine_test()
    direct()
    bounds()
