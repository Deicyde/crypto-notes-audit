"""Enumerate observable input arrays independently of Lean's proof."""
from itertools import product

assert __debug__, "Run Python without -O"


def views(n, w, packed):
    cap = 1 << w
    b = w if packed else 1
    for x in range(1 << n):
        # A separate integer model with little-endian cells and no list access.
        data = tuple((x >> (i * b)) % (1 << b) for i in range((n + b - 1) // b))
        array = (n,) + data if packed else data
        reads = tuple(v % cap for v in (array + (0,) * cap)[:cap])
        view = (w, len(array) % cap, reads)
        memory = data + (0,) * (cap - len(data))
        assert len(memory) == cap
        assert sum(v << (i * b) for i, v in enumerate(memory)) == x
        yield view, (n % cap, n // cap, memory)


def check(W, packed):
    possible = complete = True
    seen = {}
    for n, w in enumerate(W):
        for view, start in views(n, w, packed):
            prior = seen.setdefault(view, start)
            possible &= prior[1] == start[1]
            complete &= prior == start
    expect_full = (W[0] != 1 or W[2] != 1) if packed else W[1 << W[0]] != W[0]
    expect_reader = W[2] != 1 if packed else W[1 << W[0]] != W[0]
    assert (possible, complete) == (expect_full, expect_reader)
    return possible, complete


widths = [[w for w in (1, 2, 3) if n <= 1 << w] for n in range(9)]
schedules = list(product(*widths))
print(f"{len(schedules)} schedules on lengths 0 through 8, widths 1 through 3")
print(f"{sum(1 << n for n in range(9))} strings per schedule per layout")
for packed in (False, True):
    results = [check(W, packed) for W in schedules]
    label = "packed" if packed else "bitwise"
    print(f"{label}: {sum(p for p, _ in results)} preserve the length verdict, "
          f"{sum(c for _, c in results)} preserve all cells and both registers")
    print(f"{label}: {sum(p and not c for p, c in results)} preserve only the verdict of these two tests")
