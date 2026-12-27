"""Exact binomial test at theta=1/4+atan(1/1024)/pi, lengths 1 through 256."""
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
L = 1024
d = L*L+1
# exp(2 pi i theta) = (x+i y)/d. No floating-point arithmetic.
x, y = -2*L, L*L-1
assert x*x+y*y == d*d
powers = [(1,0)]
for _ in range(256):
    a, b = powers[-1]
    powers.append((x*a-y*b, x*b+y*a))
old_num = old_den = 1
up = down = 0
for n in range(1,257):
    values = []
    for s in (0,1):
        a = b = 0
        for k in range(n+1):
            weight = (-1 if ((k-s)//2)%2 else 1)*comb(n,k)*d**(n-k)
            a += powers[k][0]*weight
            b += powers[k][1]*weight
        values.append(a*a+b*b)
    num = max(values)
    den = (4*L*L*d)**n
    target = (L**n+1)**2 if n%2 else L**(2*n)+1
    assert 2*num*L**(2*n) == target*den
    if n > 1:
        sign = num*old_den - old_num*den
        if n%2:
            assert sign > 0
            up += 1
        else:
            assert sign < 0
            down += 1
    old_num, old_den = num, den
print(f"D=4, tan(pi*offset)=1/{L}: 256 exact maxima over the two shifted digits")
print(f"After dividing by the upper bound: {down} strict falls and {up} strict rises from length 1 to 256")
