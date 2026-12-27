"""Exact partial traces of sparse real pure states, using bit masks for systems."""
from itertools import product, permutations
from fractions import Fraction as F
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Enable assertions")

families = tuple(tuple(range(i,j)) for i,j in ((0,6),(6,12),(12,20),(20,28)))
a,b,c,d = (group[0] for group in families)

def mask(indices):
    return sum(1 << i for i in indices)

def reduced(ket, keep):
    """Return the normalized density matrix as nonzero (row, column) entries."""
    norm = sum(v*v for v in ket.values())
    bits = mask(keep)
    assert bits.bit_count() == len(keep)
    def compress(x):
        return sum(((x >> pos) & 1) << i for i,pos in enumerate(keep))
    result = defaultdict(F)
    for (x,v),(y,w) in product(ket.items(),repeat=2):
        if (x^y) & ~bits == 0:
            result[compress(x),compress(y)] += F(v*w,norm)
    return {k:v for k,v in result.items() if v}

def matched(ket, groups):
    count = 0
    for group in groups:
        for i,j in permutations(group,2):
            assert reduced(ket,[i,j]) == {(0,0):F(1,2),(3,3):F(1,2)}
            assert reduced(ket,[j]) == {(0,0):F(1,2),(1,1):F(1,2)}
            count += 1
    return count

# A coherent superposition of all 16 repeated words.
cat = {}
for x,y,z,t in product(range(2),repeat=4):
    word = sum(bit*mask(group) for bit,group in zip((x,y,z,t),families))
    cat[word] = (-1)**(x*y+y*z+z*t)
assert len(cat)==16 and len(reduced(cat,range(28)))==16**2
assert reduced(cat,[a,b,c,d]) == {(i,i):F(1,16) for i in range(16)}
assert matched(cat,families)==172
print("Coherent input: 172 zero conditional entropies, 16 uniform original outcomes")

# A and B have fixed spares. The two active qubits are conditionally entangled.
ab,cd = mask([a,b]),mask(families[2]+families[3])
psi = {0:2, ab:1, cd:1, ab+cd:2}
assert matched(psi,families[2:])==112
rho = reduced(psi,[a,b,c,d])
for i,j in product(range(16),repeat=2):
    x,y,z,t = ((i>>k)&1 for k in range(4))
    u,v,w,s = ((j>>k)&1 for k in range(4))
    expected = F((1+(x==z))*(1+(u==z)),10) if x==y and u==v and z==t==w==s else 0
    assert rho.get((i,j),0)==expected
r = reduced(psi,[a,b])
assert r=={(0,0):F(1,2),(3,3):F(1,2),(0,3):F(2,5),(3,0):F(2,5)}
# These are the two eigenvalues on span(00,11). The partial transpose has
# a separate block on span(01,10) with eigenvalues +/- 2/5.
assert (r[0,0]+r[0,3],r[0,0]-r[0,3])==(F(9,10),F(1,10))
assert reduced(psi,[a,c])==reduced(psi,[b,c])=={
    (0,0):F(2,5),(1,1):F(1,10),(2,2):F(1,10),(3,3):F(2,5)}
print("Conditional input: 112 zero C,D terms, AB eigenvalues 9/10 and 1/10")
print("AB partial transpose minimum -2/5, conditional A and B spectra {1/5,4/5}")

# Three symmetric systems with entangled two-system marginals.
w = {1:1,2:1,4:1}
for i,j in permutations(range(3),2):
    pair = reduced(w,[i,j])
    assert pair == {k:F(1,3) for k in [(0,0),(1,1),(2,2),(1,2),(2,1)]}
    assert reduced(w,[j]) == {(0,0):F(2,3),(1,1):F(1,3)}
    assert pair[0,0]*pair.get((3,3),0)-pair[1,2]**2 == -F(1,9)
print("Three members: 6 zero terms, partial transpose principal minor -1/9")
