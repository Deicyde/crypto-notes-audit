"""Finite checks of descriptions and the charged binary-search construction."""
from itertools import product
from functools import lru_cache


def header(s):
    h = 1
    while (1 << h) + h < s:
        h += 1
    return h


@lru_cache(maxsize=2048)
def selector(q):
    if len(q) < 2:
        return 0
    h = header(len(q))
    i = sum(b << j for j, b in enumerate(q[:h]))
    return q[h+i] if h+i < len(q) else 0


def bits(x, width):
    return tuple((x >> j) & 1 for j in range(width))


def check_selection():
    # At s=6 each entry chooses input 0 or input 1. Setting those inputs
    # to zero and one makes every table recoverable from 16 evaluations.
    s = 6
    h = header(s)
    K = s-h
    assert h == 2 and K == 4 and s-2*h == 2 and K+1 <= s
    heads = [bits(i, h) for i in range(K)]
    seen = set()
    for table in product((0, 1), repeat=K*K):
        signature = []
        for col in heads:
            ys = tuple(selector(col+table[i*K:(i+1)*K]) for i in range(K))
            signature.extend(selector(row+ys) for row in heads)
        seen.add(tuple(signature))
    assert len(seen) == 2**16
    print("s=6: distinct 16-point signatures =", len(seen))
    for s in (8, 128, 1024):
        h = header(s)
        K = s-h
        D = s-2*h
        lower = (D**(K*K)-1).bit_length()
        b = (2*s+1).bit_length()
        upper = s*(5+s.bit_length()+s*b)+b
        S = 100*(s+2)**3
        assert lower <= upper <= S
        print(f"s={s}: selector lower={lower}, binary-index upper={upper}, Lean S={S}")


# A separate fixed test oracle. The two unary headers delimit nu and r.
# Payloads use little-endian bit order. An XOR gate complements the reply.
@lru_cache(maxsize=2048)
def test_oracle(q):
    if q.count(0) < 2:
        return 0
    nu = q.index(0)
    start = nu+1
    r = q.index(0, start)-start
    payload = q[start+r+1:]
    if r < 1 or len(payload) != 2*nu+r.bit_length():
        return 0
    number = lambda v: sum(b << i for i, b in enumerate(v))
    x = number(payload[:nu])
    z = number(payload[nu:2*nu])
    j = number(payload[2*nu:])
    if j > r:
        return 0
    # The sentinel compares z with x. Other tests need be correct only
    # at the exact count and return 1 for every underestimate.
    yes = z < x or (z == x and (j == r or (3*x+1) >> j & 1))
    return 1 - int(yes)


def build(nu, r, outputs):
    # Wire 0 and 1 are free constants, then nu input wires, then gates.
    gates = []
    data = tuple(range(2, 2+nu))
    prefix = (1,)*nu + (0,) + (1,)*r + (0,)
    def copy(z, j):
        query = prefix + data + tuple(z) + bits(j, r.bit_length())
        pos = 2+nu+len(gates)
        gates.extend([("oracle", query), ("xor", (pos, 1))])
        return pos+1

    count = [0]*nu
    for digit in reversed(range(nu)):
        count[digit] = 1
        count[digit] = copy(count, r)
    result = tuple(copy(count, j) for j in outputs)
    cost = sum(1 + (len(args) if kind == "oracle" else 0) for kind, args in gates)
    t = len(prefix)+2*nu+r.bit_length()+2
    assert cost == t*(nu+len(outputs))
    assert len(gates) == 2*(nu+len(outputs))
    return gates, result


def run(gates, outputs, x, nu):
    wires = [0, 1, *bits(x, nu)]
    for kind, args in gates:
        vals = tuple(wires[i] for i in args)
        wires.append(test_oracle(vals) if kind == "oracle" else vals[0] ^ vals[1])
    return tuple(wires[i] for i in outputs)


def check_compression():
    cases = 0
    for nu in range(7):
        for r in range(1, 6):
            for selected in [tuple(range(r))] + [(i,) for i in range(r)]:
                gates, out = build(nu, r, selected)
                for x in range(2**nu):
                    expected = bits(3*x+1, r)
                    assert run(gates, out, x, nu) == tuple(expected[i] for i in selected)
                    cases += 1
    print("Full output and one-bit compression: exact answers and additive costs on", cases, "runs.")


if __name__ == "__main__":
    check_selection()
    check_compression()
