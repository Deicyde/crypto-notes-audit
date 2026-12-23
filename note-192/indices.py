"""Certified bit lengths for the variable 1+2*encode([0]*e), with no enormous allocation."""


def bits(power, precision):
    # Maintain lo * 2^scale <= a_i <= hi * 2^scale using outward rounding.
    lo = hi = scale = 0
    for _ in range(power):
        lo, hi = lo*lo + int(scale == 0), hi*hi + 1
        trim = max(hi.bit_length() - precision, 0)
        lo >>= trim
        hi = (hi + (1 << trim) - 1) >> trim
        scale = 2*scale + trim
    if lo.bit_length() != hi.bit_length():
        raise ValueError("Increase precision")
    # Multiplication by two and appending a final one add exactly one bit.
    return lo.bit_length() + scale + 1


def direct():
    a = 0
    for e in range(21):
        assert bits(e, 80) == (2*a+1).bit_length()
        if e < 20:
            a = a*a + 1
    print("Direct integer checks passed through exponent 20")


def main():
    direct()
    for e in (4,8,16,32,40,48,56,64):
        nbits = bits(e, 96)
        assert nbits == bits(e, 192) == bits(e, 256)
        assert nbits >= (1 << (e-2)) + 2
        print(f"exponent {e:2}: {nbits:,} bits, {(nbits+7)//8:,} bytes per binary name")
    assert bits(64, 96) == 5420468292299013564

if __name__ == "__main__":
    main()
