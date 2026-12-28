"""Check the polynomial-basis argument in Advice.md using integer arithmetic."""
from collections import Counter
from itertools import combinations, product


def mul(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        b >>= 1
    return value


def qr(a, b):
    assert b
    q = 0
    while a.bit_length() >= b.bit_length():
        d = a.bit_length()-b.bit_length()
        q ^= 1 << d
        a ^= b << d
    return q, a


def rem(a, b):
    return qr(a, b)[1]


def exact(a, b):
    q, r = qr(a, b)
    assert r == 0
    return q


def gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return a


def polys(n):
    for f in range((1 << n)+1, 2 << n, 2):
        if all(rem(f, m) for m in range(3, 2 << (n//2), 2)):
            yield f


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            d = row.bit_length()
            if d not in pivots:
                pivots[d] = row
                break
            row ^= pivots[d]
    return len(pivots)


def bilinear(n, f):
    # Rows of the matrix of the constant bit of z*x*y in this power basis.
    Q = 1 << n
    rows = []
    for z in range(Q):
        bit = [rem(z << j, f) & 1 for j in range(2*n-1)]
        rows.append([sum(bit[i+j] << i for i in range(n)) for j in range(n)])
        assert rank(rows[-1]) == (n if z else 0)
    return rows


def correlations(n):
    Q = 1 << n
    binary = Counter(mul(a, b) for a in range(Q) for b in range(Q))
    collision = sum(c*c for c in binary.values())
    assert collision*2 == (3*n+2)*Q**2
    moduli = list(polys(n))
    if n > 6:
        print(f"N={n} product collisions={collision} moduli={len(moduli)}")
        return
    triple = Counter()
    for ab, count in binary.items():
        for c in range(Q):
            triple[mul(ab,c)] += count
    assert sum(triple.values()) == Q**3
    forms = {f:bilinear(n,f) for f in moduli}
    nums = []
    for f, g in combinations(moduli, 2):
        # Fix the first three factors. Summing the sign over the last two
        # contributes Q times the kernel size of the difference matrix.
        num = 0
        for s, count in triple.items():
            u, v = forms[f][rem(s,f)], forms[g][rem(s,g)]
            num += count * (Q**2 >> rank([a^b for a,b in zip(u,v)]))
        assert 0 <= num and 2*num <= (3*n+4)*Q**4
        if n <= 3:
            def sign(inputs):
                h = 1
                for a in inputs:
                    h = mul(h,a)
                return 1-2*((rem(h,f)^rem(h,g)) & 1)
            assert num == sum(sign(t) for t in product(range(Q), repeat=5))
        nums.append(num)
    print(f"N={n} product collisions={collision} modulus pairs={len(nums)}"
          + (f" max correlation={max(nums)}/{Q**5}" if nums else ""))


def orbit(v, f):
    while True:
        yield v
        v = rem(mul(v, v), f)


def annihilator(v, f):
    pivots = {}
    for j, x in enumerate(orbit(v, f)):
        combination = 1 << j
        while x and x.bit_length() in pivots:
            y, c = pivots[x.bit_length()]
            x ^= y
            combination ^= c
        if not x:
            return combination
        pivots[x.bit_length()] = x, combination


def apply(poly, v, f):
    z = 0
    for j, x in zip(range(poly.bit_length()), orbit(v,f)):
        if (poly >> j) & 1:
            z ^= x
    return z


def normal(n, f):
    v, p = 0, 1
    for j in range(n):
        w = 1 << j
        q = annihilator(w, f)
        r = exact(q, gcd(p, q))
        h = 1
        for _ in range(n):
            h = mul(h, r)
        drop = gcd(p, h)
        keep = gcd(q, h)
        v = apply(drop,v,f) ^ apply(exact(q,keep),w,f)
        p = mul(exact(p,drop),keep)
        assert annihilator(v,f) == p
    assert p == (1 << n) + 1
    cols = [x for _, x in zip(range(n), orbit(v,f))]
    assert rank(cols) == n
    return cols


def threshold(n, k):
    """Number of full-period rotation classes with minimum word >= k."""
    if k == 1 << n:
        return 0
    w = format(k, f"0{n}b")
    forbidden = [w[:j]+"0" for j, bit in enumerate(w) if bit == "1"]
    trans = [[] for _ in range(n)]
    for j in range(n):
        for bit in "01":
            z = w[:j]+bit
            if not any(z.endswith(s) for s in forbidden):
                trans[j].append(max(i for i in range(n) if z.endswith(w[:i])))
    # Each accepted periodic sequence has exactly one consistent state
    # before its first bit. Compute traces for all divisor lengths.
    dp = [[int(i==j) for j in range(n)] for i in range(n)]
    least = {}
    for h in range(1,n+1):
        new = [[0]*n for _ in range(n)]
        for i, row in enumerate(dp):
            for j, ways in enumerate(row):
                for target in trans[j]:
                    new[i][target] += ways
        dp = new
        if n % h == 0:
            least[h] = sum(dp[i][i] for i in range(n)) - sum(
                c for d,c in least.items() if h % d == 0)
    assert least[n] >= 0 and least[n] % n == 0
    return least[n] // n


def by_rank(n, index):
    # Index zero is the largest minimum rotation.
    low, high = 0, 1 << n
    while high-low > 1:
        k = (low+high)//2
        if threshold(n,k) > index:
            low = k
        else:
            high = k
    return low


def modulus(n, f, cols, k):
    s = format(k,f"0{n}b")
    assert all(s[j:]+s[:j] > s for j in range(1,n))
    x = 0
    for bit, column in zip(s,cols):
        if bit == "1":
            x ^= column
    # Compute the degree-n relation by reducing the powers of x.
    pivots = {}
    val = 1
    for i in range(n+1):
        y, z = val, 1 << i
        while y and y.bit_length() in pivots:
            r, w = pivots[y.bit_length()]
            y ^= r
            z ^= w
        if not y:
            assert i == n
            return z
        pivots[y.bit_length()] = y, z
        val = rem(mul(val, x),f)
    raise AssertionError


def indexing(n):
    f = next(polys(n))
    cols = normal(n,f)
    count = threshold(n,0)
    assert (1 << n) - (1 << (n//2+1)) <= count*n <= 1 << n
    if n <= 9:
        patterns = [format(k,f"0{n}b") for k in range(1 << n)]
        minima = [k for k,s in enumerate(patterns)
                  if all(s < s[j:]+s[:j] for j in range(1,n))]
        for k in range((1 << n)+1):
            assert threshold(n,k) == sum(x >= k for x in minima)
        assert [by_rank(n,i) for i in range(count)] == minima[::-1]
        assert {modulus(n,f,cols,k) for k in minima} == set(polys(n))
        print(f"N={n} all {count} moduli and {2**n+1} thresholds verified")
    else:
        indices = (0, count//2, count-1)
        found = [modulus(n,f,cols,by_rank(n,i)) for i in indices]
        assert len(set(found)) == len(indices)
        print(f"N={n} count={count} first, middle, last={found}")


for n in range(2,10):
    correlations(n)
for n in range(2,17):
    indexing(n)
