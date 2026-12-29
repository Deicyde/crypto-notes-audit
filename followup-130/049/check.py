"""Check the threshold at all quarter-width endpoints on a rational grid."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for i in range(-16,33):
    # Units of 1/16 of the reference threshold scale.
    possible = {j>=8 for j in range(i-4,i+5)}
    assert (True in possible) == (i>=4)
    assert (False in possible) == (i<12)
print("49 scaled mean values checked, both outputs possible on [1/4, 3/4)")
