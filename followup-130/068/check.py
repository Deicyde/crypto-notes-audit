"""Count binary v by v matrices of each rank by appending one row at a time."""

if not __debug__:
    raise SystemExit("Use Python without -O")

for r in (1, 2, 3):
    v = 8 * r**2
    counts = [1]
    for i in range(v):
        new = [0] * (i + 2)
        for j, count in enumerate(counts):
            new[j] += count * 2**j
            new[j + 1] += count * (2**v - 2**j)
        counts = new
    total = 2**(v * v)
    assert sum(counts) == total
    assert counts[0] == 1 and counts[1] == (2**v - 1)**2
    low = sum(counts[:r**2 + 1])
    assert low * 2**(49 * r**4) <= 4 * total
    if r == 1:
        assert low == 65026
    print(f"r={r}, side={v}, count at or below cutoff={low}, bound holds")
