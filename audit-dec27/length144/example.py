"""Independent integer check of the finite instance in Remark 5.4."""
from math import comb


def ceil_div(a, b):
    return (a + b - 1) // b


n = 2**20
m, x, e, s, g, t = 1340, 1276, 114, 61974, 60, 43
q = n - 2*m
A = ceil_div(1046*n, 1000)
r = e*x
k = r+s
eta = 2*(x+t)+1
xi = 2*x+eta+t+2+g*ceil_div(x+s+eta+2, x-g)
M = q-k
E = k+2*(A-q)+1+xi+t
assert min(q, m, x, e, s, g, t) > 0 and x <= m
assert q <= A and 2*g < x and r+2*s <= q
assert q*2**(x+t+1) <= 2**m
assert e*ceil_div(q, x)*2**t <= 2**g
assert 2*s+2*x+2*eta+4 <= e*(x-2*g)
actual = comb(M, s)
required = (s+1)*2**E
assert actual >= required
assert 6*2**40 < 2**t
print(f"Remark 5.4  n={n}  q={q}  A={A}  M={M}  E={E}")
print(f"binomial bit length={actual.bit_length()}  required bit length={required.bit_length()}")
print(f"floor(log2(binomial / required))={(actual // required).bit_length()-1}")
print("All seven conditions hold and 6 / 2^43 < 1 / 2^40.")
