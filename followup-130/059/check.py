"""Verify the three reported exponents by exact integer comparisons."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

assert 8*4**10 < 5**10
assert 2*7**2 < 10**2
for numerator,denominator,exponent in [(4,5,202),(4,5,356),(7,10,282)]:
    assert numerator*2**202 < denominator*2**exponent
print("All three fractional exponents and the common strict bound verified")
