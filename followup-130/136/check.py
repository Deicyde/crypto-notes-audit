"""Check unary growth and the separate minimum-value side condition."""


def example(n):
    return 1 << (max(0, n.bit_length()-1) + 1)


for n in range(1025):
    assert n < example(n) <= max(2, 2*n)
    for k in range(1, 17):
        for d in range(1, k+1):
            q = example(n+k+d)
            assert q >= k+d and q & (q-1) == 0 and q <= 2*(n+k+d)
assert example(1) == 2 < 2+2
print("Checked the original size at 1025 inputs and the shifted size at 139400 triples.")
