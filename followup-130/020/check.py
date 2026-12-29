"""Check the specialization with exact integer arithmetic at binary powers."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for L in range(4, 1025):
    n = 1 << L
    length = (n+L-1)//L
    assert n <= length*L <= 2*n
    assert n**2 >= L*length**2
print("Checked both ratio inequalities for n = 2^L, L from 4 through 1024")
