"""Separate the rounded and unrounded numerical tolerances by an exact rational."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Lower bound 2^(2 sqrt(2)) > 2^(45/16) > 512/73 > 7.
assert 45**2 < 8*16**2
assert 2**45 * 73**16 > 512**16
assert 512 > 73*7
# Upper bound 2^(2 sqrt(2)) < 2^3.
assert 8 < 3**2
print("The denominator is strictly between 512/73 and 8, and floors to 7")
print("73/512 meets the rounded tolerance and exceeds the unrounded tolerance")
