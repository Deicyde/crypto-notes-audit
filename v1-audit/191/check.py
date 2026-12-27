"""Note 191. Direct integer products for the one-entry affine target family."""
from functools import lru_cache
from itertools import product

# Six entries (a,b,c,d,x,y) stand for rows [a b x], [c d y], [0 0 1].
I = (1, 0, 0, 1, 0, 0)


def mul(g, h):
    a, b, c, d, x, y = g
    e, f, k, l, z, w = h
    return (a*e+b*k, a*f+b*l, c*e+d*k, c*f+d*l, x+a*z+b*w, y+c*z+d*w)


def inv(g):
    a, b, c, d, x, y = g
    assert a*d - b*c == 1
    return d, -b, -c, a, b*y-d*x, c*x-a*y


def power(g, n):
    if n < 0:
        return power(inv(g), -n)
    out = I
    while n:
        if n % 2:
            out = mul(out, g)
        g = mul(g, g)
        n //= 2
    return out


def prod(gs):
    out = I
    for g in gs:
        out = mul(out, g)
    return out


def shear(j, k):
    return (1, k, 0, 1, 0, 0) if j % 2 else (1, 0, k, 1, 0, 0)


def factor(j, sign, alpha=0, beta=0):
    u, v = alpha + sign*400*beta, 2*beta
    return shear(j, sign*400)[:4] + ((u, v) if j % 2 else (v, u))


def gamma(p):
    x = shear(1, 2)
    u = mul(x, shear(2, 2*p))
    return prod((u, x, inv(u)))


def target(t):
    return (-195, 472, -88, 213, t, 0)


def orbit():
    assert mul(gamma(2), inv(gamma(1))) == target(0)
    h = I[:4] + (159, 66)
    for k in range(-200, 201):
        assert prod((power(h, k), target(0), power(h, -k))) == target(12*k)
    print("Conjugacy check: all 401 integers from -200 through 200")


# Numerator and denominator for the packed-counter update.
RATIO = {"i1": (2, 1), "d1": (1, 2), "z1": (1, 1),
         "i2": (3, 1), "d2": (1, 3), "z2": (1, 1)}


def allowed(op, a):
    prime = 2 if op[1] == "1" else 3
    return op[0] == "i" or (op[0] == "d") == (a % prime == 0)


def labels(j, op, last, alternate=True):
    p, q = RATIO[op]
    return (factor(j+1, 1, 6*p//q, 6),
            factor(j, 1, -6*q//p, -6),
            factor(j+1, -1 if alternate and j % 2 else 1, 6 if last else 0))


@lru_cache(None)
def block(j, op, a, b, last, alternate):
    A, B, C = labels(j, op, last, alternate)
    return prod((power(A, a), power(B, b), C))


def pattern(guesses, alternate=True):
    out = factor(1, 1)
    for j, (op, a, b) in enumerate(guesses, 1):
        out = mul(out, block(j, op, a, b, j == len(guesses), alternate))
    return out


def check_guesses():
    guesses = [(op, a, b) for op in RATIO for a in range(1, 5)
               if allowed(op, a) for b in range(1, 5)]
    for length in range(1, 4):
        hits = 0
        for gs in product(guesses, repeat=length):
            t, y = pattern(gs)[4:]
            valid = gs[-1][2] == 1 and all(
                RATIO[op][0]*a == RATIO[op][1]*b and
                (i == 0 or gs[i-1][2] == a)
                for i, (op, a, b) in enumerate(gs))
            assert (y == 0) == valid
            if valid:
                assert t == 6*gs[0][1]
                hits += 1
        print("Operations, guesses, axis hits:", length, len(guesses)**length, hits)
    # Remark 7.3. Three ratio-one operations, with appropriate residue guards.
    gs = (("z1", 1, 2), ("z1", 319603, 320402), ("z2", 802, 2))
    assert all(allowed(op, a) for op, a, _ in gs)
    assert pattern(gs, False)[4:] == (6, 0)
    assert pattern(gs, True)[5] != 0
    print("Sign control: false hit (6,0) with constant signs only")


# Test machine. The first two states are the proposed guard. Then accept even
# first counters by emptying them while alternating states E and O.
# A nonzero test decrements. 'sink' stands for an infinite increment loop.
TEST = {"check": (2, "sink", "take"), "take": (1, "E", "sink"),
        "E": (1, "O", "halt"), "O": (1, "E", "sink")}


def run(x, y):
    state, ops = "check", []
    while state in TEST:
        counter, positive, zero = TEST[state]
        a = 2**x * 3**y
        if (x if counter == 1 else y):
            op, dst = "d"+str(counter), positive
            if counter == 1:
                x -= 1
            else:
                y -= 1
        else:
            op, dst = "z"+str(counter), zero
        assert allowed(op, a % 6)
        ops.append((state, op, dst, a, 2**x * 3**y))
        state = dst
    return ops if state == "halt" and x == y == 0 else None


def walk(ops):
    edges = [("start", factor(1, 1), ("c", "check", 0))]
    for j, (src, op, dst, a, b) in enumerate(ops, 1):
        r = src, op, dst
        A, B, C = labels(j, op, dst == "halt")
        assert edges[-1][2] == ("c", src, (j-1) % 2)
        for k in range(1, a+1):
            edges.append((edges[-1][2], A, ("a", r, j % 2, k % 6)))
        assert allowed(op, edges[-1][2][-1])
        for _ in range(b):
            edges.append((edges[-1][2], B, ("b", r, j % 2)))
        edges.append((edges[-1][2], C, "finish" if dst == "halt"
                      else ("c", dst, j % 2)))
    # Append inverse shears at the finish, right to left.
    for _, g, _ in reversed(edges[:]):
        h = inv(g[:4] + (0, 0))
        assert h in [shear(j, k) for j in (1, 2) for k in (-400, 400)]
        edges.append(("finish", h, "finish"))
    return edges


def check_walks():
    nums = {"start": 1, "finish": 2}

    def wrap(src, g, dst):
        u = gamma(nums.setdefault(src, len(nums)+1))
        v = gamma(nums.setdefault(dst, len(nums)+1))
        return prod((gamma(1), inv(u), g, v, inv(gamma(1))))

    loop = wrap("finish", shear(1, 400), "finish")
    back = wrap("finish", shear(1, -400), "finish")
    assert mul(loop, back) == I
    hits = []
    for x, y in product(range(8), range(3)):
        ops = run(x, y)
        assert (ops is not None) == (x % 2 == 1 and y == 0)
        if ops is None:
            continue
        edges = walk(ops)
        gs = [wrap(*e) for e in edges]
        t = 6*2**x
        assert prod(gs) == target(t)
        # The extra finish loops do not form a path here. Together they vanish.
        assert edges[0][2] != "finish"
        assert prod(gs[:1]+[loop, back]+gs[1:]) == target(t)
        assert prod(gs[:1]+[loop]+gs[1:]) != target(t)
        hits.append(t)
    print("Toy machine: 24 starts, successful translations:", hits)
    print("Inserted disconnected loop pairs preserve all hits, single loops do not")


if __name__ == "__main__":
    orbit()
    check_guesses()
    check_walks()
