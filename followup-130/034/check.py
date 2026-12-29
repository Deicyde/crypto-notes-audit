"""Check restricting an error-free bit-string map to two encoded bits."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for t in range(1,12):
    def embed(b):
        return (b,) + (0,)*(t-1)
    for b in range(2):
        assert embed(b)[0] == b
    assert len({embed(b) for b in range(2)}) == 2
assert 2**0 < 2
print("Both bit embeddings worked for lengths 1 through 11, zero length excluded")
