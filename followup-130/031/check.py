"""Check the lower threshold in the integer-root reindexing."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for i in range(1, 65):
    for degree in range(1, 9):
        for L in range(2*i*i, 2*i*i + 4*i):
            q = L//i
            assert L < i*(q+1) <= q*q
            assert L**degree <= q**(2*degree)
print("Verified the first four quotient blocks at degrees 1 to 8 and root orders 1 to 64")
