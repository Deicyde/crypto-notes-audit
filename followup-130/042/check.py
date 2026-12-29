"""Test exact logarithmic exponents on binary powers."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for j in range(1, 33):
    for beta in range(2, 6):
        for L in range(1, 100):
            if L**(beta-1) >= j:
                assert L**beta >= j*L
# For L = 2^r and beta = 1 + 1/r, L^beta = 2^(r+1).
for r in range(1, 100):
    L = 2**r
    assert (2*L)**r == L**(r+1)
print("Fixed-exponent thresholds and 99 varying-exponent examples checked")
