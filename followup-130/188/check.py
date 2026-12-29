"""Compare bit truncation, zero padding and numeric rounding on a fixed rational grid."""

from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run without -O")


def encode(t, w):
    return t < 0, int(abs(t) * (1 << w)) % (1 << (2 * w))


def value(code, w):
    sign, bits = code
    return (-1 if sign else 1) * Fraction(bits, 1 << w)


tests = 0
for big in range(6):
    for w in range(big + 1):
        for i in range(-4096, 4097):
            t = Fraction(i, 64)
            large = encode(t, big)
            small = encode(t, w)
            crop = large[0], (large[1] >> (big - w)) % (1 << (2 * w))
            pad = small[0], small[1] << (big - w)
            assert crop == small and value(pad, big) == value(small, w)
            if abs(t) < 1 << w:
                assert abs(t - value(small, w)) < Fraction(1, 1 << w)
            elif abs(t) == 1 << w:
                assert value(small, w) == 0
            tests += 1
print("Signed width and input checks:", tests)
for t in (Fraction(15, 4), Fraction(4), Fraction(-4)):
    print(t, "at width 2:", encode(t, 2), "decoded", value(encode(t, 2), 2))
