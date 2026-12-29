"""Check the clock identity and positive-round message count."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for rounds in range(1, 101):
    m = rounds - 1
    assert 2*m+3 == 2*rounds+1
    for length in range(2, 102):
        assert rounds*length == rounds*(length-2) + 2*rounds
assert 1 != max(1-2, 0)+2
print("10000 clock identities checked, with length 1 excluded as required")
