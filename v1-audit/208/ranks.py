"""Enumerate every vector, compute ranks from images, and interpolate over F2."""
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Enable assertions")

def dot(x,y):
    return (x & y).bit_count() % 2

def apply(columns,v):
    w = 0
    for i,col in enumerate(columns):
        if v >> i & 1:
            w ^= col
    return w

cube = range(8)
basis = (1,2,4)
ranks = []
traces = []
codes = []
for x,c in enumerate((0,1,2,1,6,3,3,2)):
    if x:
        assert dot(x,c)
    cols = [v ^ x*dot(v,c) if x else 0 for v in basis]
    codes.append(sum(v << (3*i) for i,v in enumerate(cols)))
    image = {apply(cols,v) for v in cube}
    assert all(apply(cols,v)==v for v in image)
    traces.append(sum(dot(v,col) for v,col in zip(basis,cols)) % 2)
    ranks.append(len(image).bit_length()-1)
    assert len(image) == 1 << ranks[-1]

for b in basis:
    for x in cube:
        if x & b:
            codes[x] ^= codes[x ^ b]
degree = max(x.bit_count() for x in cube if codes[x])
assert degree == 2 and traces == [0]*8 and ranks == [0]+[2]*7
spectrum = [sum(Fraction(ranks[x]*(-1)**dot(s,x),24) for x in cube) for s in cube]
assert spectrum == [Fraction(7,12)]+[Fraction(-1,12)]*7
mass = sum(abs(spectrum[s]) * Fraction(1,44)**s.bit_count() for s in range(1,8))
cap = min(spectrum[0],1-spectrum[0])
assert mass == Fraction(5941,1022208) < cap
print('degree',degree,'traces',traces,'ranks',ranks)
print('normalized spectrum',*[str(x) for x in spectrum])
print('weighted mass',mass,'bound',cap)
