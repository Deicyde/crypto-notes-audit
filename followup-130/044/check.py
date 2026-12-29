"""Check only the indexing of words and numbered states."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for n in range(3, 601, 6):
    for i in range(n):
        indices = tuple(3*(i//3)+j for j in range(3))
        assert all(0 <= k < n for k in indices)
        assert indices[i%3] == i
for rounds in range(1,101):
    assert [k+1 for k in range(rounds+1)] == list(range(1,rounds+2))
print("100 admissible word layouts and 100 round ranges checked")
