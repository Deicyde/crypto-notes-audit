"""Count disjoint monomial families for the additional Note 193 lower bound."""
from collections import Counter
from fractions import Fraction as F
from math import comb


def check_kernels(Q, special):
    """Check binary kernel generators by formal expansion for the small examples."""
    q = Q*Q
    m = q//2
    checked = 0
    extra = range(Q) if special else range(1)
    for d in range(Q):
        for f in extra:
            groups = {}
            for c in range(Q):
                for b in range(1, m-d-f):
                    groups.setdefault((b+Q*c) % (q-1), []).append((c, b))
            for group in groups.values():
                n = len(group)
                assert n <= Q
                for u in range(n-1):
                    pivots = {}
                    for i, (c, b) in enumerate(group):
                        col = sum((comb(c, j) % 2) << j for j in range(u+1))
                        coeff = 1 << i
                        while col:
                            p = col.bit_length()-1
                            if p not in pivots:
                                pivots[p] = col, coeff
                                break
                            col ^= pivots[p][0]
                            coeff ^= pivots[p][1]
                        if col:
                            continue
                        # After factoring the common powers, coefficients of
                        # z^j x^(m+u-e-j) y^B with j <= u must vanish.
                        terms = Counter()
                        for k, (c0, b0) in enumerate(group):
                            if coeff & (1 << k):
                                for j in range(min(c0, u)+1):
                                    exponent = b0 + Q*(c0-j)
                                    terms[j, 1 + (exponent-1) % (q-1)] += comb(c0, j)
                        assert not any(v % 2 for v in terms.values())
                        checked += 1
                    assert len(pivots) <= u+1
    return checked


for Q in (4, 8):
    for special in (False, True):
        checked = check_kernels(Q, special)
        print(f"q={Q*Q}, extra coordinate={special}, sample kernel vectors verified={checked}")

Q = 256
q, m, p = Q**2, Q**2//2, Q//2
assert all(sum(max(n-u-1, 0) for u in range(Q-1)) == comb(n, 2)
           and comb(n, 2) >= (p-1)*(n-F(p, 2)) for n in range(Q+1))
ratios = []
for special in (False, True):
    extra = range(Q) if special else range(1)
    # Direct sum over (d,f). The e choices and the two axes have equal totals.
    axis = sum(m-d-f for d in range(Q) for f in extra)
    gain = 2*len(extra)*sum((p-1)*(Q*(m-d-f-1)-(q-1)*p//2)
                            for d in range(Q) for f in extra)
    assert gain == 2*Q**(1+2*special)*(p-1)*(
        Q*(m-1)-Q*(1+special)*(Q-1)//2-(q-1)*p//2)
    ratio = F(axis**2 + gain, q**(3+special))
    ratios.append(ratio)
    print(f"q={q}, extra coordinate={special}, gain={gain}, fraction >= {ratio} ({float(ratio):.12f})")

coefficient = 2*ratios[0]+ratios[1]-F(5, 8)
assert F(1007090179, 8589934592) < coefficient < F(7969, 65536)
print(f"improved coefficient >= {coefficient} ({float(coefficient):.12f})")
