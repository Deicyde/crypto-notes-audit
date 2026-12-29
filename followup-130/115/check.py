if not __debug__:
    raise SystemExit("Use Python without -O")

for n in range(3, 513):
    paper = [[i - 1 for i in range(1, n-1) if i % 3 == j % 3] for j in (1,2,3)]
    formal = [list(range(j, n-2, 3)) for j in (0,1,2)]
    assert paper == formal
    q, r = divmod(n - 2, 3)
    for j, starts in enumerate(formal):
        assert len(starts) == q + (j < r)
        wires = [w for i in starts for w in (i, i+1, i+2)]
        assert len(set(wires)) == len(wires) and all(0 <= w < n for w in wires)
    assert sorted(sum(formal, [])) == list(range(n-2))
print("Compared the two layer schedules at all 510 widths from 3 to 512")

def apply(order):
    state = list("10000")
    for i in order:
        state[i], state[i+1] = state[i+1], state[i]
    return "".join(state)

assert (apply([0,1,2]), apply([2,1,0])) == ("00010", "01000")
print("Forward and reversed outputs at width 5:", apply([0,1,2]), apply([2,1,0]))
