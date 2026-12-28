"""Reconstruct the parameter, field and path examples in Simulation.md."""
from math import isqrt


def lg(n):
    return (n - 1).bit_length()


def params(t, w):
    H = isqrt(isqrt(t - 1)) + 1
    assert (H - 1)**4 < t <= H**4
    h = H**2
    b0 = (t + h - 1) // h
    m = (b0 + 1) * h * b0 * w
    u0 = 2 * lg(8 * H * b0 * w) + 2 * H * lg(m)
    u = 1
    while u < u0:
        u *= 3
    b = ((b0 * w + u - 1) // u) * u
    R, L = 2 * H * b, lg(2 * u)
    assert (R + 1) * m**H <= 1 << u
    assert h * b0 >= t and b0 <= H**2 and b % u == 0
    return H, h, b0, u, b, L


def basis(eta, u):
    """Power of the basis generator, with one bit per coefficient."""
    e = eta % (3 * u)
    if e < 2 * u:
        return 1 << e
    return (1 << (e - u)) ^ (1 << (e - 2 * u))


def pack(indices, u):
    result = 0
    for i in indices:
        result ^= 1 if i == 0 else basis(i, u) ^ basis(-i, u)
    return result


def unpack_at(packed, i, u):
    """Multiply by the trace-dual element, then apply u trace terms."""
    prod = 0
    while packed:
        q = (packed & -packed).bit_length() - 1
        packed &= packed - 1
        for e in ((0,) if i == 0 else (u - i, i - u)):
            prod ^= basis(q + e, u)
    trace = 0
    # The trace is linear, so apply it separately to each basis monomial.
    while prod:
        j = (prod & -prod).bit_length() - 1
        prod &= prod - 1
        for _ in range(u):
            trace ^= basis(j, u)
            j = 2 * j % (3 * u)
    return trace


def branch(r):
    t = n = 1 << (4 * r)
    w = n.bit_length()
    H, h, b0, u, b, L = params(t, w)
    assert H == 2**r and b0 == H**2 and n < 2**w
    # Constant state 1, with the least significant bit written last.
    chunks = [[] for _ in range(b // u)]
    for pos in range(w - 1, b0 * w, w):
        chunks[pos // u].append(pos % u)
    encoded = [pack(chunk, u) for chunk in chunks]
    j, i = divmod(b0 * w - 1, u)
    assert unpack_at(encoded[j], i, u) == 1
    # All registers within a phase are identical. With mu=1, the matrix M
    # is the identity, and the update is XOR with the fixed packed block.
    states = [[0] * (b // u)]
    for _ in range(H):
        states.append([x ^ y for x, y in zip(states[-1], encoded)])
    assert not any(states[-1]) and unpack_at(states[-2][j], i, u) == 1
    # A branch choosing one nonzero coefficient of that block.
    p = (encoded[j] & -encoded[j]).bit_length() - 1
    chi = 1 ^ 1  # the 1+r_H factor has value 1
    for g in range(H, 0, -1):
        assert chi == (states[g][j] >> p) & 1
        # Choose q=p. The M leaf would have value one. Descend to z.
        assert (basis(p, u) >> p) & 1
        old = (states[g-1][j] >> p) & 1
        assert chi == old ^ 1
        chi = old
    assert chi == 0
    print(f"n={n} w={w} u={u} phases={H} mu-bits={2*h*u} output=1 leaf={chi}")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions")
    for n in (1, 2, 16, 256, 65536):
        H, h, b0, u, b, L = params(2, n)
        assert h == 4 and L > h and n < 2**n
        print(f"t=2 n=w={n} h={h} u={u} L={L}")
    for r in range(1, 6):
        branch(r)
