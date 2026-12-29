"""Verify message sizes and mean payload accounting exactly."""
from fractions import Fraction as Q

j, k = 15, 32768
pk = 2*(16 + j*k)
ct = 2*(j*k + j*j + 32)
assert (pk, ct) == (983_072, 983_554)
p = Q(863, 1000)
mean_bound = sum((1-p)**i for i in range(100))
assert mean_bound < 1/p < Q(116, 100)
assert (pk + ct)/p < 2_278_826
print(f"Public key {pk}, ciphertext {ct}, payload per attempt {pk+ct} bytes")
print(f"Expected payload at most {(pk+ct)/p} bytes, strictly below 2278826")
