"""Count exceptional tapes with integral lengths."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for t in range(1, 33):
    for r in range(33):
        allowed = (1 << r)//(1 << t)
        assert (allowed == 0) == (r<t)
        assert (allowed == 1) == (r==t)
print("Checked the exact tape thresholds for 1056 length pairs")
