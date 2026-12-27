"""Finite tests for Note 149. Standard library only. Run without -O."""


def ip_sign(z, m):
    return (-1) ** ((z & (z >> m) & ((1 << m) - 1)).bit_count())


def check_flats(m):
    """Enumerate every affine flat once, via cosets of each direction space."""
    N = 1 << m
    universe = set(range(N * N))
    sign = [ip_sign(z, m) for z in range(N * N)]
    assert sum(sign) == N
    origin = frozenset([0])
    seen, todo = {origin}, [origin]
    total = best = zeros = ones = 0
    while todo:
        U = todo.pop()
        unseen = universe.copy()
        while unseen:
            a = min(unseen)
            S = frozenset(a ^ u for u in U)
            unseen -= S
            W = U | S
            if W not in seen:
                seen.add(W)
                todo.append(W)
            total += 1
            G = sum(sign[z] for z in S)
            assert -N // 2 <= G <= N
            best = max(best, abs(N - 2 * G))
            if G == len(S):
                zeros = max(zeros, len(S))
            if G == -len(S):
                ones = max(ones, len(S))
    assert (best, zeros, ones) == (2 * N, N, N // 2)
    assert sum(sign[z] for z in universe if (z & 1) and (z >> m) & 1) == -N // 2
    print(f"m={m}  {len(seen)} directions, {total} nonempty flats, "
          f"max advantage 1/{N}, max zero/one flat {zeros}/{ones}")


def check_cover(m, polynomial):
    """Check the actual OR gates and their AND on all assignments."""
    N = 1 << m
    q = N // 2

    def mul(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= polynomial
        return c

    def trace(a):
        c = 0
        for _ in range(m - 1):
            c ^= a
            a = mul(a, a)
        assert c in (0, 1)
        return c

    assert all({mul(x, y) for y in range(q)} == set(range(q)) for x in range(1, q))

    def form(t, z, w):
        x, y = mul(t, z % q), mul(t, w % q)
        return (trace(mul(x, y)) ^ (trace(x) & trace(y))
                ^ ((z // q) & trace(y)) ^ ((w // q) & trace(x)))

    maps = []
    for t in range(q):
        images = [sum(form(t, z, 1 << i) << i for i in range(m)) for z in range(N)]
        assert all(images[x ^ y] == images[x] ^ images[y] for x in range(N) for y in range(N))
        maps.append(images)
    zeros = 0
    for z in range(N):
        for w in range(N):
            # A nonzero mask means at least one violated linear equation.
            gates = [bool(z)] + [bool(w ^ images[z]) for images in maps]
            expect = ip_sign((w << m) | z, m) == -1
            assert all(gates) == expect
            assert gates.count(False) == (q + 1 if not (z or w) else int(not expect))
            zeros += int(not expect)
    assert zeros == N * (N + 1) // 2
    print(f"m={m}  {q + 1} OR gates and 1 AND agree on all {N*N} inputs, {zeros} zeros")


if __name__ == "__main__":
    for dim in [1, 2, 3]:
        check_flats(dim)
    for dim, poly in [(2, 0b11), (4, 0b1011), (6, 0b100101)]:
        check_cover(dim, poly)
