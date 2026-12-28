"""A negative control for Note 191. All matrix operations use integers."""
from itertools import product

I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def mul(A, B):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*B)) for row in A)


def power(A, n):
    assert n >= 0
    B = I
    while n:
        if n & 1:
            B = mul(B, A)
        A = mul(A, A)
        n //= 2
    return B


def factor(i, sign, alpha, beta):
    k = 400*sign
    x, y = alpha + k*beta, 2*beta
    if i % 2:
        return ((1, k, x), (0, 1, y), (0, 0, 1))
    return ((1, 0, y), (k, 1, x), (0, 0, 1))


def guard(op, x):
    return {"Z1": x % 2 != 0, "Z2": x % 3 != 0, "D1": x % 2 == 0}[op]


def label(steps, alternate):
    # The last entry counts edges, so large powers need no expanded list.
    blocks = [(1, 1, 0, 0, 1)]
    for j, (op, a, b) in enumerate(steps, 1):
        assert a > 0 and b > 0 and guard(op, a % 6)
        u, v = (3, 12) if op == "D1" else (6, 6)
        blocks += [(j+1, 1, u, 6, a), (j, 1, -v, -6, b),
                   (j+1, (-1)**j if alternate else 1, 6 if j == len(steps) else 0, 0, 1)]
    H = I
    for i, s, alpha, beta, count in blocks:
        H = mul(H, power(factor(i, s, alpha, beta), count))
    # Right-multiply by the reverse list of inverse linear parts, using end loops.
    T = H
    for i, s, _, _, count in reversed(blocks):
        T = mul(T, power(factor(i, -s, 0, 0), count))
    assert all(T[i][j] == I[i][j] for i in range(3) for j in range(2))
    assert T[2] == I[2] and (T[0][2], T[1][2]) == (H[0][2], H[1][2])
    return (T[0][2], T[1][2]), sum(b[-1] for b in blocks)


def check(name, steps, expected):
    good, length = label(steps, True)
    bad, loops = label(steps, False)
    assert good != expected and bad == expected and loops == length
    print(name, "guard residues", [a % 6 for _, a, _ in steps])
    print("edges before cleanup", length, "cleanup loops", loops)
    print("all positive after cleanup", bad, "linear part I")
    print("alternating after cleanup", good, "linear part I")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    pairs = [(1, 2), (319603, 320402), (802, 2)]
    choices = [ops for ops in product(("Z1", "Z2"), repeat=3)
               if all(guard(op, a) for op, (a, b) in zip(ops, pairs))]
    assert len(choices) == 4 and all(ops[2] == "Z2" for ops in choices)
    assert all(guard(op, 1) for ops in choices for op in ops)
    print("Remark 7.3, legal rule assignments", len(choices), "all pass at packed value 1")
    check("Remark 7.3", [(op, a, b) for op, (a, b) in zip(choices[0], pairs)], (6, 0))
    fake = [("Z2", 2, 5), ("Z2", 2398808, 2404805), ("Z1", 6005, 5), ("D1", 2, 1)]
    assert [guard(op, 2) for op, _, _ in fake[:3]] == [True, True, False]
    check("Input 1", fake, (12, 0))
