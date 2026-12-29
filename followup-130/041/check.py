"""Check the two parameter changes and their numerical margins."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for t in range(3, 1025):
    for c in range(10):
        assert 3*t**c <= t**(c+1)
    assert 2**(t+1) < 3*2**t <= 2**(t+2)
print("Both margins checked for parameters 3 through 1024")
