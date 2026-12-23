"""Note 195, Lemma 5.2. Use y=0, m=2, h=8 and q=64.

At y=0 all factors are I + a(x) E1. Since E1 is nonzero with
E1^2 = 0, products add the polynomials a. Track a by the set of
exponents with coefficient 1. The example only uses coefficients
and shifts in the prime subfield F2 of the paper's 64-element field.
"""

if not __debug__:
    raise RuntimeError("Run this check without Python optimization.")


from math import comb


def shifted(poly):
    """Expand a(x+1) in characteristic two via repeated squaring."""
    out = set()
    for exponent in poly:
        term = {0}
        for i in range(exponent.bit_length()):
            power = 1 << i
            if exponent & power:
                term ^= {e + power for e in term}
        out ^= term
    return out


def truncate(poly, cutoff):
    return {i for i in poly if i < cutoff}


def main():
    for n in range(65):
        assert shifted({n}) == {j for j in range(n + 1) if comb(n, j) % 2}

    q, h = 64, 8
    v = {h}  # I + x^8 E1
    w = set()  # Empty product I
    for k in range(1, 5):
        cutoff = q**k
        # (x^(q^(k-1)) - x^(q^k))^8 in characteristic two
        w ^= {h * q**(k - 1), h * cutoff}
        assert w == {h, h * cutoff}
        assert truncate(w, cutoff) == v and max(w) > h
        # Left multiplication by u1(1) adds the constant polynomial 1.
        assert shifted(v) == (v ^ {0})
        assert shifted(w) == w
        error = truncate(shifted(w) ^ (w ^ {0}), cutoff)
        assert error == {0}
        print(f"k={k}, P={cutoff}, exponents={sorted(w)}")
        print("  W and V agree modulo x^P. Translation error modulo x^P is E1 for W and zero for V.")


if __name__ == "__main__":
    main()
