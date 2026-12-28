"""Check a family of graph paths and the separator carries using integer arithmetic."""
from fractions import Fraction

# Operations used in the paths. Each tuple is (6*rho, 6/rho, guard on a mod 6).
OPS = {
    "Z1": (6, 6, lambda a: a % 2 != 0),
    "I1": (12, 3, lambda a: True),
    "Z2": (6, 6, lambda a: a % 3 != 0),
    "D2": (2, 18, lambda a: a % 3 == 0),
}
# States 0 to 3 form the prefix, 4 is the loop and 5 is halt.
EDGES = {(0, "Z1"): 1, (1, "I1"): 2, (2, "I1"): 3, (3, "Z2"): 4,
         (4, "Z2"): 4, (4, "D2"): 5}
D = 1197
I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def mul(A, B):
    cols = tuple(zip(*B))
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in cols) for row in A)


def power(A, n):
    M = I
    while n:
        if n % 2:
            M = mul(M, A)
        A = mul(A, A)
        n //= 2
    return M


def block(i, sign, alpha, beta):
    k = 400*sign
    x, y = alpha + k*beta, 2*beta
    if i % 2:
        return ((1, k, x), (0, 1, y), (0, 0, 1))
    return ((1, 0, y), (k, 1, x), (0, 0, 1))


def path(r):
    yield from [("Z1", 1, 1), ("I1", 1, 2), ("I1", 2, 4), ("Z2", 4, 4),
                ("Z2", 4, 1)]
    a = 478798
    for j in range(6, 6+r):
        b = a + (-1)**(j-1)*D
        yield "Z2", a, b
        a = b + 400*D
    yield "D2", 3, 1


def check(r):
    z, w, b0, state = 0, 0, 1, 0
    M = block(1, 1, 0, 0)
    for j, (op, a, b) in enumerate(path(r), 1):
        t, h, guard = OPS[op]
        assert a > 0 and b > 0 and guard(a % 6)
        state = EDGES[state, op]
        u = 6*b0 + w - 400*z - 6*a
        w = (-1)**(j-1)*z - a*(400*u + t) + 6*b
        nxt = (-1)**j*(-b*(400*w - h) - 6*a + u)
        if j < 5:
            assert u == w == nxt == 0 and b*6 == t*a and a == b0
        elif j == 5:
            assert (u, w, nxt) == (0, -18, -6*D)
        elif j < 6+r:
            assert u == w == 0 and nxt == z == -6*D and 6*b > 196*abs(nxt)
            assert a % 3 == b % 3 == 1
            last = b
        else:
            assert nxt != 0 and b == 1 and t*a == 6*b
        if u or w:
            assert max(6*a + abs(u), 6*b + abs(w)) <= 196*max(abs(z), abs(nxt))
        if j >= 5:
            jump = 6*b + w - 400*nxt
            assert jump*nxt < 0 and abs(jump) >= 204*abs(nxt)
        z, b0 = nxt, b
        M = mul(M, power(block(j+1, 1, t, 6), a))
        M = mul(M, power(block(j, 1, -h, -6), b))
        M = mul(M, block(j+1, (-1)**j, 6 if state == 5 else 0, 0))
    assert state == 5 and (M[0][2], M[1][2]) != (6, 0)
    print(f"r={r}, last passive ratio b/D={Fraction(last,D)}, final z={z}, target rejected")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for length in [1, 2, 3, 6, 19, 64, 127]:
        check(length)
