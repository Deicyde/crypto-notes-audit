"""Construct DIMACS instances at power-of-two bit lengths for Width.md."""

def parameters(k):
    target = 1 << (k-3)
    lo, hi = 1, target
    def length(m):
        return 9 + len(str(m)) + 8*m
    while hi > lo + 1:
        j = (lo + hi)//2
        if length(j) <= target:
            lo = j
        else:
            hi = j
    r = target - length(lo)
    assert 0 <= r <= 8 <= lo
    assert length(lo) + r == target < length(lo+1)
    return lo, r

for k in range(10, 1001):
    m, r = parameters(k)
    if k <= 24:
        raw = f"p cnf 3 {m}\n".encode('ascii') + b"-1 2 3 0\n"*r + b"1 2 3 0\n"*(m-r)
        assert 8*len(raw) == 2**k
        print(k, "bits", 2**k, "clauses", m, "negative signs", r)
print("Header and clause counts checked for 10 <= k <= 1000")
