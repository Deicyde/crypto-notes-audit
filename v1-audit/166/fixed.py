"""Check cut equations on an actual right-moving machine for nine-lane liveness."""
from collections import deque

h, q, kept = 9, 2051, 1026
full = (1 << h) - 1
states = range(full + q)
identity = tuple(states)


def subset(x):
    return x if x <= full else 0


def empty(i):
    return full + i if i else 0


def letter(x, name):
    a = subset(x)
    if name == "S":
        if a == 0:
            return empty(((x - full if x else 0) + 1) % q)
        return (a & ~3) | ((a & 1) << 1) | ((a & 2) >> 1)
    if name == "R":
        return x if not a else ((a << 1) & full) | (a >> (h - 1))
    if name == "A":
        return x if not a else a | ((a & 1) << 1)
    assert name == "D"
    return a & ~1 if a else empty(min(x - full if x else 0, kept-1))


def product(*maps):
    ans = identity
    for f in maps:
        ans = tuple(f[i] for i in ans)
    return ans


def power(f, n):
    ans = identity
    while n:
        if n % 2:
            ans = product(ans, f)
        f = product(f, f)
        n //= 2
    return ans


def loss(*maps):
    # In Fix(e) a vector is (v after S, v). For each word w ending
    # with e, insert all equations v(x) = v(f_w(x)).
    pivots = {}
    for f in maps:
        for i in states:
            row = (1 << i) ^ (1 << f[i])
            while row:
                lead = row.bit_length()
                if lead not in pivots:
                    pivots[lead] = row
                    break
                row ^= pivots[lead]
    return len(pivots)


S, R, A, D = letters = [tuple(letter(i, c) for i in states) for c in "SRAD"]
for f, images in zip(letters, [
        [1 << (i ^ 1 if i < 2 else i) for i in range(h)],
        [1 << ((i + 1) % h) for i in range(h)],
        [3] + [1 << i for i in range(1, h)],
        [0] + [1 << i for i in range(1, h)]]):
    for x in states:
        t = 0
        for i, image in enumerate(images):
            if subset(x) & (1 << i):
                t |= image
        assert subset(f[x]) == t

seen, queue = {full}, deque([full])
while queue:
    i = queue.popleft()
    for f in letters:
        if f[i] not in seen:
            seen.add(f[i])
            queue.append(f[i])
assert seen == set(states)
print("states reachable", len(seen), "transition checks", 4 * len(states))

E = power(S, 2 * q)
assert E == power(R, h) == identity
raw = product(S, A, S)
fixed = product(power(product(S, S), q-1), S, A, S)
assert all(subset(raw[i]) == subset(fixed[i]) for i in states)
c = loss(A)
assert c == 128 and loss(raw) == c + q - 1 > 8*c and loss(fixed) == c
print("initial loss", c, "eight-edge budget", 8*c)
print("raw swap loss", loss(raw), "corrected loss", loss(fixed))

# Permutation words sending the original two lanes to each ordered pair.
# Their inverses are also words, since S and R have orders dividing 2q and h.
words = {(0, 1): (identity, identity)}
queue = deque(words)
generators = [(S, power(S, 2*q-1)), (R, power(R, h-1))]
while queue:
    a, b = queue.popleft()
    f, inv = words[a, b]
    for g, back in generators:
        pair = (g[1 << a].bit_length()-1, g[1 << b].bit_length()-1)
        if pair not in words:
            words[pair] = product(f, g), product(back, inv)
            queue.append(pair)
edges = {}
for (a, b), (f, inv) in words.items():
    assert product(f, inv) == product(inv, f) == identity
    step = edges[a, b] = product(inv, A, f)
    for x in states:
        r = subset(x)
        assert subset(step[x]) == (r | (1 << b) if r & (1 << a) else r)
    assert loss(step) == c
assert len(edges) == h*(h-1) and edges[1, 0] == fixed
print("corrected ordered edges", len(edges), "each with loss", c)

incoming = [edges[i, 0] for i in range(1, 5)]
outgoing = [edges[0, j] for j in range(5, 9)]
eight = incoming + outgoing
detours = [product(i, j) for i in incoming for j in outgoing]
common = loss(*eight)
assert loss(*eight, *detours) == common <= 8*c
print("joint loss of eight corrected edges", common, "additional loss of sixteen detours", 0)
print("joint loss replacing just the first by the raw swap", loss(raw, *eight[1:]))
bad_detours = [product(i, j) for i in [raw, *incoming[1:]] for j in outgoing]
assert loss(bad_detours[0]) > 8*c
print("loss of first raw detour", loss(bad_detours[0]), "all sixteen", loss(*bad_detours))


def chain(steps):
    # All words begin and end with e, so idempotence of the state map
    # suffices for the cut relation to be idempotent.
    current = D
    assert product(D, D) == D
    dims = [len(states)-loss(current)]
    graph = [(i, j) for i in range(1, 5) for j in range(5, 9)]
    for k, step in enumerate(steps, 1):
        prior = current
        next_map = product(current, step, current)
        current = power(next_map, kept)
        assert product(current, current) == current
        assert loss(current, prior) == loss(current)
        for x in states:
            expected = subset(x) & ~1
            for i, j in graph[:k]:
                if subset(x) & (1 << i):
                    expected |= 1 << j
            assert subset(current[x]) == expected
        dims.append(len(states)-loss(current))
    return dims


good = chain(detours)
bad = chain(bad_detours)
print("corrected chain, dimensions", *good)
print("raw chain, dimensions", *bad)
print("total corrected and raw losses", good[0]-good[-1], bad[0]-bad[-1])
assert good[0]-good[-1] <= 8*c < bad[0]-bad[1]
