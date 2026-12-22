"""Independent finite checks of the note 187 example. No Lean source is imported."""
from fractions import Fraction
from itertools import product

# For any fixed first two entries there is exactly one suitable third.
# Test the uniform first-three-entry count at a small nontrivial modulus.
q = 4**3
hits = sum((a + b + c) % q == 0 for a,b,c in product(range(q), repeat=3))
assert hits == q**2
print(f'q = {q}, {hits} / {q**3} successful triples = {Fraction(hits,q**3)}')

rho, theta, x, iota, tau = 3, 2, 3, 1, 10
threshold = 2*max(1,iota*rho) - Fraction(iota*(2-theta-2*x), 2)
assert threshold == 9 and tau > threshold
print(f'Exponent threshold = {threshold} < {tau}')
for m in [4, 5, 8, 16, 32]:
    n = 2**(m*m)
    N, S, P = n, n**theta, n**rho
    assert N * 2**(m+7) <= P
    assert n**3 <= P*16 and P <= n**3 and n <= S
    assert P == 2**(3*m*m) and Fraction(1,P) == Fraction(1,n**x)
    search_bits = n*(P-1).bit_length() + 1 + 3*(n-1).bit_length()
    decision_bits = 3*N*(2*N).bit_length() + 1
    assert search_bits <= S and decision_bits <= N**tau
    assert 1-Fraction(1,N**5) > 0
    print(f'L = 2^{m*m}, length and wire budgets pass, p = 2^-{3*m*m}')
