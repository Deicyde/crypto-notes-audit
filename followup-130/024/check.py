"""Compare the three relative additions using tenth powers."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

gaps = [2023-1340, 3563-1980, 2825-2640]
assert min(gaps) == 185
for gap in gaps:
    assert 250000**10 < 2**gap
print("Ten times the three exponent gaps", gaps)
print("Each relative increase is below 4 parts per million")
