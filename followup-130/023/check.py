"""Check the nonintegral denominator without floating point."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# 45/16 < 2 sqrt(2) < 3.
assert 45**2 < 8*16**2 and 8 < 3**2
assert 7**16 < 2**45
print("7 < 2^(2 sqrt(2)) < 8, so the reciprocal ceiling is 1/8")
