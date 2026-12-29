from fractions import Fraction

if not __debug__:
    raise SystemExit("Use Python without -O")

for length in range(1, 7):
    n = 2**length
    for i in range(n):
        for j in range(n):
            errors = sum(((r & i).bit_count() + (r & j).bit_count()) % 2 for r in range(n))
            assert errors == (0 if i == j else n // 2)
    print(f"length={length}, checked {n**3} triples")
assert Fraction(4**4, 2 * 2**16) == Fraction(1, 512)
