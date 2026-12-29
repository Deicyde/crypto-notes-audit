from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Use Python without -O")

scale = F(512, 127)**2
paper = scale * F("0.015")
formal = scale * ((F("1.02") * F("0.12"))**2 + F("0.0003"))
assert paper < F("0.244") < formal < F(1, 4)
assert formal == F(1564852224, 6300390625)
assert 2 * (F(1, 2) - F(1, 4))**2 == F(1, 8)
print(f"Paper estimate {paper}, formal estimate {formal}")
for c in range(256):
    phase = F(2*c + 1, 512)
    assert (F(1, 4) <= phase < F(3, 4)) == (64 <= c < 192)
count = 0
for length in range(257):
    for ones in range(length + 1):
        for bit in (0, 1):
            errors = ones if bit == 0 else length - ones
            if (2 * ones > length) != bit:
                assert 2 * errors >= length
            count += 1
print(f"Checked 256 centers and {count} cases for the vote")
