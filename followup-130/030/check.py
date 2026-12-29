"""Test the boundary and the polynomial identity."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for s in range(2, 10001):
    slack = s**3 - ((s+1)*(s+2)+1)
    assert slack == (s-3)*(s+1)**2 + 2*s
    assert (slack >= 0) == (s >= 3)
print("Checked sizes 2 through 10000, slack at sizes 2 and 3 equals -5 and 6")
