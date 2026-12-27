"""Source-level replay for Note 162. Python 3.10+, no dependencies."""
from itertools import product
from math import isqrt

# The operand order for the load is destination, address.
code = [('load', 0, 2)] + [('store', 3, 3)] * 3 + [('print', 1)]
N = sum(i[1] if i[0] == 'load' else 0 for i in code) + len(code) + 2 + 2
w = 2
W = (N+4)*N*w
B = 1 << (N*w)
mask = (1 << w) - 1
x = (1, 0, 0, 0)


def pack(pc, addr, data, accepts, regs):
    fields = [2*accepts + int(pc >= len(code)), pc, addr, data, *regs]
    assert len(fields) == N+4
    return sum((v % B)*B**j for j, v in enumerate(fields))


def unpack(u):
    def field(i): return (u//B**i) % B
    return (field(1), field(2) & mask, field(3) & mask,
            (u >> 1) & 1, [field(4+i) & mask for i in range(N)])


def canonical(u):
    return unpack(u)[0] < N and pack(*unpack(u)) == u


def source(u):
    pc, addr, _, _, r = unpack(u)
    return r[2] if pc == 0 else addr


def written(u):
    return unpack(u)[1:3]


def step(u, v, zero):
    # zero=True replaces all noncanonical state/data arguments by zero answers.
    if zero and (not canonical(u) or v > mask):
        return 0
    pc, addr, data, accepted, r = unpack(u)
    if pc < len(code):
        name, i, *arg = code[pc]
        if name == 'load':
            r[i] = v & mask
        elif name == 'store':
            addr, data = r[i], r[arg[0]]
        else:
            accepted = int(r[i] == 1)
        pc += 1
    return pack(pc, addr, data, accepted, r)


def run(block, zero, clear_high=False):
    def initial(addr):
        if clear_high and addr > mask:
            return 0
        i = (addr & mask)*block
        return sum(b << j for j, b in enumerate(x[i:i+block]))
    mem = {i: initial(i) for i in range(5)}
    regs = [len(x) & mask, len(x) >> w] + [0]*(N-2)
    states = [pack(0, 0, mem[0], 0, regs)]
    trace = []
    for _ in range(6):
        addr = source(states[-1])
        assert addr <= mask
        s = step(states[-1], mem[addr], zero)
        assert canonical(s)
        states.append(s)
        a, v = written(s)
        assert a <= mask
        mem[a] = v
        trace.append((a, v, mem[0], mem[4]))
    assert [s & 3 for s in states] == [0]*5 + [3, 3]
    return states, trace


assert N == 9 and W == 234 and len(x) <= 2**w
print(f"w={w}, N={N}, W={W}, B={B}, initial nonzero cells=2^{W-w}")
s, trace = run(1, False)
for block in [1, w]:
    assert run(block, False) == (s, trace)
    assert run(block, True) == (s, trace)
    other, clean = run(block, False, clear_high=True)
    assert other == s
    assert [v[:3] for v in clean] == [v[:3] for v in trace]
    assert all(v[3] == 0 for v in clean)
assert trace[:2] == [(0, 1, 1, 1), (0, 0, 0, 1)]
print("Steps 1..5 (write address, write data, cell 0, cell 4):", trace[:5])
print("First halt at step 5, output 1. Both layouts and both completions agree.")
bad = 7*B
assert not canonical(bad) and step(bad, 0, False) == bad+1 and step(bad, 0, True) == 0
print(f"Non-encoding u={bad}, next(u,0)={bad+1} vs 0")

# The padded second word is vectorOf(state 2) + c * vectorOf(state 6).
# Coordinates outside the union of their supports force zero bits.
side = 2
D = (side+1)*side**2*W
p = next(j for j in range(D+2, 2*(D+1)+1)
         if all(j % f for f in range(2, isqrt(j)+1)))
assert p == 2819
active = [j for j in range(W) if (s[2] | s[6]) >> j & 1]
terms = []
for bits in product((0, 1), repeat=len(active)):
    u = sum(b << j for b, j in zip(bits, active))
    if (u & (s[2] & ~s[6])) != (s[2] & ~s[6]):
        continue  # These coordinates are identically one for every c.
    # Both reads must give zero. At the last history slot every possible
    # write is (0,0), killing dependence on all earlier memory contents.
    flags = []
    for zero in (False, True):
        assert source(u) == 0 and written(u) == (0, 0)
        v = step(u, 0, zero)
        assert source(v) == 0 and written(v) == (0, 0)
        flags.append(v & 1)
    terms.append((u, bits, flags))

different = total = total_zero = 0
for c in range(p):
    z = [((s[2] >> j & 1) + c*(s[6] >> j & 1)) % p for j in active]
    norm = lean = clean = 0
    for u, bits, (f, f0) in terms:
        weight = 1
        for b, t in zip(bits, z):
            weight = (weight * (t if b else 1-t)) % p
        if u == bad:
            assert weight == (c**4 * (1-c)**2) % p
        norm += weight
        lean += weight*f
        clean += weight*f0
    assert norm % p == 1
    assert lean % p == c and clean % p == c*c % p
    if c:
        different += (lean-clean) % p != 0
        total += lean
        total_zero += clean
assert len(terms) == 64 and different == p-2
assert total % p == total_zero % p == 0
print(f"p={p}, support candidates={len(terms)}, differing nonzero rounds={different}/{p-1}")
print("First new halt bit: c versus c^2. Both sums over nonzero c are 0.")
