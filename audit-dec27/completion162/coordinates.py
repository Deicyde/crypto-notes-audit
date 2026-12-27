"""Exact integer coefficients for both new words of the inner extension in #98.

A direct restriction to the seven possibly live coordinates.  All other
registers, both address and data fields, and both read words are zero.
"""
from itertools import product
from math import isqrt

w, N = 2, 9
W, shift = (N+4)*N*w, N*w
B = 2**shift
p = 2819
assert 12*W+1 < p <= 2*(12*W+1)
assert all(p % d for d in range(2, isqrt(p)+1))

# Least significant coefficient first.  Maximum degree is six.
def mul_linear(a, intercept, slope):
    z = [0]*7
    assert a[6] == 0
    for j in range(6):
        z[j] += a[j]*intercept
        z[j+1] += a[j]*slope
    return z

def step(q, validate):
    halt, accept, pc, r0, r1 = q
    assert pc in (0, 2, 3, 4, 6, 7)
    if validate and halt != int(pc >= 5):
        return (0, 0, 0, 0, 0)
    if pc == 0:
        r0 = 0                          # load from address r2 = 0
    if pc == 4:
        accept = r1                     # print, r1 is a bit here
    if pc < 5:
        pc += 1                         # stores use r3 = 0
    return int(pc >= 5), accept, pc, r0, r1

def word(q):
    halt, accept, pc, r0, r1 = q
    return halt + 2*accept + B*pc + B**4*r0 + B**5*r1

def evaluate(a, c):
    return sum(coef*c**j for j, coef in enumerate(a)) % p

s2 = word((0, 0, 2, 1, 1))
s6 = word((1, 1, 5, 1, 1))
support = [i for i in range(W) if (s6 >> i) & 1]
assert support == [0, 1, 18, 20, 72, 90]
assert (s2 & ~s6) == 1 << 19
total = [0]*7
rows = [[[[0]*7 for _ in range(W)] for _ in range(2)] for _ in range(2)]
for bits in product(range(2), repeat=6):
    h, a, lo, hi, r, s = bits
    start = (h, a, 2 + lo + 4*hi, r, s)
    assert word(start) == (1 << 19) + sum(b << i for i, b in zip(support, bits))
    weight = [1]+[0]*6
    for i, b in zip(support, bits):
        d = (s2 >> i) & 1
        weight = mul_linear(weight, d, 1) if b else mul_linear(weight, 1-d, -1)
    total = [x+y for x, y in zip(total, weight)]
    for validate in [0, 1]:
        q = start
        for j in range(2):
            q = step(q, validate)
            z = word(q)
            assert z < 1 << W
            for i in range(z.bit_length()):
                if (z >> i) & 1:
                    row = rows[validate][j][i]
                    for k, a in enumerate(weight):
                        row[k] += a

assert total == [1]+[0]*6
assert rows[0][0][0] == [0,1,0,0,0,0,0]
assert rows[1][0][0] == [0,0,1,0,0,0,0]
print('Rows are coefficients of Lean minus zero-on-invalid, powers c^0 through c^6.')
print('64 candidates. Total weight:',total)
for j in range(2):
    changed = []
    for i, (left, right) in enumerate(zip(rows[0][j], rows[1][j])):
        delta = [x-y for x,y in zip(left,right)]
        if any(delta):
            assert evaluate(delta,0) == 0
            assert evaluate(delta,1) == 0
            values = [evaluate(delta,c) for c in range(1,p)]
            assert sum(values) % p == 0
            changed.append(i)
            print('word',j+1,'bit',i,delta,'nonzero rounds',sum(x != 0 for x in values))
    print('word',j+1,'changed',len(changed),'unchanged',W-len(changed))
print('No change after summing any coordinate over the 2818 nonzero scalars.')
