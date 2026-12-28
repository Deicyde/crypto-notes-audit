"""Finite checks for Cost.md. Python 3.10 or later."""
from itertools import product
from math import isqrt

if not __debug__:
    raise SystemExit("Enable assertions.")


def run(x, start, read, nxt, write, value):
    # Independent forward memory update. Address zero starts at zero and can be overwritten.
    memory = [0, x[0] if x else 0]
    states, data = [start], []
    for _ in range(3):
        old = states[-1]
        data.append(memory[read[old]])
        new = nxt[2 * old + data[-1]]
        states.append(new)
        memory[write[new]] = value[new]
    return tuple(states + data)


def consistent(x, maps, row):
    start, read, nxt, write, value = maps
    if row[0] != start:
        return False
    for j in range(1, 4):
        old, new, data = row[j - 1], row[j], row[3 + j]
        if nxt[2 * old + data] != new:
            return False
        address = read[old]
        for i in range(j - 1, 0, -1):
            if write[row[i]] == address:
                expected = value[row[i]]
                break
        else:
            expected = int(address == 1 and x == (1,))
        if expected != data:
            return False
    return True


# One-bit inputs and the empty input. All maps at that length and every
# possible state and data stream. Addresses and writes are forced by the maps.
bits = (0, 1)
pairs = tuple(product(bits, repeat=2))
rows = tuple(product(bits, repeat=7))
instances = 0
for maps in product(bits, pairs, product(bits, repeat=4), pairs, pairs):
    for x in ((), (0,), (1,)):
        survivors = [row for row in rows if consistent(x, maps, row)]
        assert survivors == [run(x, *maps)]
        instances += 1
print(f"one-bit instances={instances} histories={instances * len(rows)} unique matches={instances}")


def digits(v):
    return max(1, v.bit_length())


# Check the analytic upper bound for the binary fields of Job.code, including
# the full capacity n = k*(2**w - 1). No tree of exponential size is allocated.
cases = wide = 0
times = {2, 3, 5, 2**128, 2**1024 + 1}
for h in range(2, 34):
    times.update((h**4 - 1, h**4, h**4 + 1))
for w in (1, 2, 3, 4, 7, 8, 17, 100, 1024, 4096):
    for k in sorted({1, w, max(1, w - 1)}):
        capacity = k * (2**w - 1)
        for n in sorted({0, 1, capacity - 1, capacity}):
            for c in (0, 1, 17, 2**256):
                for t in sorted(times):
                    S = w + t.bit_length() - 1
                    s_max = 2*w + 9 + 4*sum(map(digits, (n, k, t, c)))
                    assert s_max <= 14*w + 4*(t.bit_length()-1) + 4*digits(c) + 13
                    H = (c + 1) * (isqrt(isqrt(t)) + 1)
                    assert c*t + c < H**4
                    assert H**12 <= (2*(c + 1))**12 * t**3
                    for a, b in ((0, 0), (1, 7), (11, 3)):
                        assert s_max**b * (H*s_max**a + 1) + H**3*s_max**a <= 3*H**3*s_max**(a+b)
                    cases += 1
                    wide += int(t <= S**4)
print(f"cost tuples={cases} direct regime={wide} remaining={cases-wide}")
