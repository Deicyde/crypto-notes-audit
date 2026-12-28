"""Direct enumeration in F_5^2. Occurrences have distinct bit positions."""
from collections import Counter
from itertools import product

q = 5
group = list(product(range(q), repeat=2))
e, f = (1, 0), (0, 1)
D = 2 * (q - 1)


def half(a):
    return [e, f] * (q - 2) + [(1, 1), (a, -a % q)]


def sums(pool):
    # After step j the entries are ordered by the first j selection bits.
    xs = [(0, 0)]
    for a, b in pool:
        xs += [((x + a) % q, (y + b) % q) for x, y in xs]
    return xs


def signed_product(pool):
    # Multiply the factors by shifting the existing array and subtracting.
    cs = {t: int(t == (0, 0)) for t in group}
    for a, b in pool:
        cs = {(x, y): (cs[(x - a) % q, (y - b) % q] - cs[x, y]) % q
              for x, y in group}
    return cs


def test_pool(label, pool, missing, scalar):
    assert all((a * d - b * c) % q for (a, b), (c, d)
               in zip(pool[::2], pool[1::2]))
    assert len(pool) % 2 == 0
    xs = sums(pool)
    cnt = Counter(xs)
    assert set(group) - set(cnt) == missing
    coefficients = Counter()
    for mask, target in enumerate(xs):
        coefficients[target] += (-1) ** (len(pool) - bin(mask).count("1"))
    cs = signed_product(pool)
    assert all(cs[t] == coefficients[t] % q == scalar for t in group)
    print(f"{label}: positions={len(pool)}, masks={len(xs)}, targets={len(cnt)}, "
          f"missing={sorted(missing)}, signed per target mod 5={scalar}, "
          f"least count={min(cnt[t] for t in group)}")
    return xs


a1, a2 = half(1), half(2)
pool = a1 + a2
assert a1[:-1] == a2[:-1]
assert a2[-1] == tuple(2*x % q for x in a1[-1])
test_pool("A1", a1, {(0, 4)}, 0)
test_pool("A2", a2, set(), 0)
xs = test_pool("combined", pool, set(), 0)
std = [i for i, v in enumerate(pool) if v == e or v == f]
test_pool("selected", [pool[i] for i in std[:D]], set(), 1)

# Compute all coefficients of every target indicator by Boolean inversion.
# For a pinned bit i, the coefficient indexed by T avoiding i is c[T]
# if fixed to 0 and c[T]+c[T union {i}] if fixed to 1.
n = len(pool)
pop = [bin(m).count("1") for m in range(len(xs))]
bits = [1 << j for j in range(n)]
least_pinned = len(xs)
tops = None
for t in group:
    coeff = [int(x == t) for x in xs]
    for b in bits:
        for base in range(b, len(xs), 2*b):
            for u in range(base, base + b):
                coeff[u] = (coeff[u]-coeff[u-b]) % q
    assert max(pop[u] for u, c in enumerate(coeff) if c) == D
    this_top = {u: c for u, c in enumerate(coeff) if c and pop[u] == D}
    if tops is None:
        tops = this_top
    assert this_top == tops
    hits = [u for u, x in enumerate(xs) if x == t]
    assert len(hits) >= 2**D
    for b in bits:
        u = next(m for m in this_top if m & b == 0)
        assert coeff[u] and (coeff[u] + coeff[u | b]) % q
        one = sum(bool(m & b) for m in hits)
        least_pinned = min(least_pinned, one, len(hits)-one)

assert least_pinned >= 2**(D-1)
print(f"All 25 indicators have degree {D} and share {len(tops)} nonzero top coefficients.")
print(f"All {2*n*len(group)} one-bit restrictions have degree {D}, "
      f"least count={least_pinned}.")
