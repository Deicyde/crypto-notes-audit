"""Compare affine matrix products, integer digits and both carry coordinates of Note 191."""
from functools import lru_cache
from itertools import product
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable Python assertions")
K = 400
I = (1, 0, 0, 0, 1, 0)  # First two rows, with last row (0,0,1).
counts = Counter()


def mul(g, h):
    a, b, x, c, d, y = g
    e, f, s, k, l, t = h
    return (a*e+b*k, a*f+b*l, a*s+b*t+x, c*e+d*k, c*f+d*l, c*s+d*t+y)


@lru_cache(None)
def block(odd, eps, alpha, beta, n):
    # Construct the actual letter, then exponentiate by squaring.
    m = K*eps
    p, q = alpha+m*beta, 2*beta
    g = (1, m, p, 0, 1, q) if odd else (1, 0, q, m, 1, p)
    out = I
    while n:
        if n % 2:
            out = mul(out, g)
        g = mul(g, g)
        n //= 2
    return out


def word(guesses, alternate=True):
    yield (1, 0, 0, 1)
    for j, (r, a, b) in enumerate(guesses, 1):
        # r = 6 times the operation ratio.
        yield (1, r, 6, a)
        yield (1, -36//r, -6, b)
        yield ((-1)**j if alternate else 1, 6 if j == len(guesses) else 0, 0, 1)


def det(x, y):
    return x[0]*y[1]-x[1]*y[0]


def inspect(data, guesses=None):
    L = len(data)
    B = [0] + [b*n for _, _, b, n in data] + [0, 0]
    A = [0] + [a*n for _, a, _, n in data] + [0]
    D = [B[i-1]+A[i]+B[i+1] for i in range(L+2)]
    q = [0] + [K*s*n for s, _, _, n in data] + [0]
    v = [(0, 1), (1, 0)]
    factors = []
    for i, row in enumerate(data, 1):
        factors.append(block(i % 2, *row))
        v.append(tuple(v[i-1][j]+q[i]*v[i][j] for j in (0, 1)))
    suff = [I]*(L+1)
    for k in reversed(range(L)):
        suff[k] = mul(factors[k], suff[k+1])
    T = (suff[0][2], suff[0][5])
    assert T == tuple(sum(d*x[j] for d, x in zip(D, v)) for j in (0, 1))
    pq = []
    pre = I
    for k, h in enumerate(suff):
        assert mul(pre, h) == suff[0]
        assert det(v[k+1], v[k]) == (-1)**k
        col1, col2 = (pre[0], pre[3]), (pre[1], pre[4])
        assert (v[k+1], v[k]) == ((col2, col1) if k % 2 else (col1, col2))
        pq.append((h[5], h[2]) if k % 2 else (h[2], h[5]))
        if k < L:
            pre = mul(pre, factors[k])
    targets = {T, (0, 0), (-6, 0), (6, 0), (1, 0), (0, 1),
               (T[0]-v[L+1][0], T[1]-v[L+1][1])}
    if guesses:
        targets.add((6*guesses[0][1], 0))
    for r, s in targets:
        digits = D.copy()
        digits[0] -= s
        digits[1] -= r
        c = [0, -digits[0]]
        for i in range(1, L+1):
            c.append(c[i-1]-q[i]*c[i]-digits[i])
        residual = (T[0]-r, T[1]-s)
        for k, (P, Q) in enumerate(pq):
            x = P+B[k]-c[k]-(r if k == 0 else 0)
            y = Q-B[k+1]-c[k+1]
            assert residual == (x*v[k+1][0]+y*v[k][0], x*v[k+1][1]+y*v[k][1])
        assert (c[L] == digits[L+1] and c[L+1] == 0) == (residual == (0, 0))
        counts["cuts"] += L+1
        if guesses is None or s:
            continue
        counts["axis"] += 1
        assert det(v[L+1], residual) == (-1)**(L+1)*c[L+1]
        assert det(v[L], residual) == (-1)**L*c[L]
        active, before, ratio, links = False, r, True, True
        for j, (t, a, b) in enumerate(guesses, 1):
            u, w, y = c[3*j-1:3*j+2]
            active |= u != 0 or w != 0
            links &= 6*a == before
            ratio &= t*a == 6*b
            before = 6*b
            assert c[3*j-2] == a*(K*u+t)-6*b+w
            assert y == -b*(K*w-36//t)-6*a+u
            if not residual[0] and not residual[1]:
                assert pq[3*j] == (6*b+w, y)
                assert pq[3*j-2] == (c[3*j-2], 6*a+u)
        assert (c[L] == 0) == (links and ratio)
        if active:
            assert abs(6+c[L+1]) >= 204
        else:
            assert c[L+1] == 6*(guesses[-1][2]-1)
        match = links and ratio and guesses[-1][2] == 1
        assert (c[L+1] == 0) == (residual == (0, 0)) == match
        counts["match"] += match
        counts["terminal_only"] += c[L] == 0 and not match
    return T


ratios = (2, 3, 6, 12, 18)
for ell, limit in ((1, 4), (2, 4), (3, 2)):
    vals = range(1, limit+1)
    for guesses in product(product(ratios, vals, vals), repeat=ell):
        inspect(tuple(word(guesses)), guesses)
    print(f"All length-{ell} guesses with exponents 1..{limit}: {(5*limit**2)**ell}")

# A run that packs two counters, uses both tests, and empties the counters.
path = [(6, 2**12, 2**12), (18, 2**12, 3*2**12)]
path += [(3, 3*2**j, 3*2**(j-1)) for j in range(12, 0, -1)]
path += [(6, 3, 3), (2, 3, 1)]
assert inspect(tuple(word(path)), path) == (6*2**12, 0)
print("16-step clearing path, initial counters (12,0):", (6*2**12, 0))
control = ((6, 1, 2), (6, 319603, 320402), (6, 802, 2))
assert inspect(tuple(word(control, False))) == (6, 0)
assert inspect(tuple(word(control)), control) != (6, 0)
print("Remark 7.3: all positive signs hit (6,0), alternating signs miss")
# General blocks with nonzero boundary beta terms. Include the empty product.
for size in range(5):
    for signs in product((1, -1), repeat=size):
        inspect(tuple((sign, 3*i-7, 2*i+1, i+2) for i, sign in enumerate(signs)))
print("All suffix cuts checked, including off-axis targets:", counts["cuts"])
print("Alternating-pattern axis targets:", counts["axis"])
print("Exact hits, exactly when c[L+1] vanishes:", counts["match"])
print("Extra acceptances when testing only c[L]=0:", counts["terminal_only"])
