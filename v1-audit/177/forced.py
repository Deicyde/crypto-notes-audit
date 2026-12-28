"""Check the local witnesses and the guarded proof transformation in Forced.md."""
from itertools import combinations_with_replacement, product

# With final bit k, q = p + M has rounded value M. Off-path
# moves of a column have the all-ones word.
pairs = 0
for k in range(1, 9):
    M = 2**k
    for p in range(1, M):
        left, right = 2*M-p, 2*M-(p+M)
        assert left ^ right == M and (left & M) and not right & M
    for p in range(M):
        right = 2*M+((p+M)//M)*M-1
        assert (2*M+p) & ~right == 0
        for q in range(M):
            left = 2*M+p-q
            assert 2*M+(p+M)-(q+M) == left
            assert not left & ~(4*M-1)
            pairs += 1
print('checked start, move and finish identities for k=1..8, move pairs', pairs)

# Compact Boolean fixture with actual nonnegative penalties.
# Two first-copy groups, two incomparable tests for each copy.
# The two bits h are high move indicators, low bits indexed by copy and test.
# p0,p1,p2,q0,q1,q2,f,h0,h1,l00,l01,l10,l11
names = ['A0','A1','A2','D00','D01','D10','D11','G','J',
         'H00','H01','H10','H11','left','right','S','K']
U = 4
domain = list(product(range(2), repeat=13))
def truth(x):
    a,b,c = (x[i]-x[i+3] for i in range(3))
    f = x[6]
    d = [a+b-x[7+1-i]-x[9+2*i+j] for i,j in product(range(2), repeat=2)]
    g = a+b-f
    j = g+c
    h = [U*j+v for v in d]
    s = sum(h)
    return [a,b,c,*d,g,j,*h,sum(h[:2]),sum(h[2:]),s,1-s]

mask = [0]*len(names)
for i,x in enumerate(domain):
    for idx,v in enumerate(truth(x)):
        if v <= 0:
            mask[idx] |= 1<<i

def candidates(n):
    return [(names[i],names[j]) for i,j in combinations_with_replacement(range(n),2)
            if mask[i] & mask[j] & ~mask[n] == 0]

assert candidates(8) == [('A2','G')]
assert all('J' in pair for pair in candidates(9))
for i in range(4):
    assert (names[3+i],'J') in candidates(9+i)
    assert all(names[3+i] in pair for pair in candidates(9+i))
assert [(names[i], names[j]) for i,j in combinations_with_replacement(range(17),2)
        if mask[i] & mask[j] == 0] == [('S','K')]
print(len(domain),'Boolean assignments, candidates for J and first H',candidates(8),candidates(9))
print('each H needs its filter even with new premise choices, only S and K are disjoint')

# All linear predicates on a two-bit cube with numbers from -2 to 2.
# Each legal semantic step is tested, including repeated premises.
functions = set()
for a,b,c in product(range(-2,3),repeat=3):
    functions.add(sum(1<<i for i,(x,y) in enumerate(product(range(2),repeat=2))
                      if a*x+b*y >= c))
def guard(f,z):
    return f | (15<<4) if z else (f<<4) | 15
n = 0
for a,b,c in product(functions,repeat=3):
    if a & b & ~c:
        continue
    for z in range(2):
        assert guard(a,z) & guard(b,z) & ~guard(c,z) == 0
        if not a & b:
            assert all(not (guard(a,z) & guard(b,z) & ~guard(k,z)) for k in functions)
    n += 1
for a,b in product(functions,repeat=2):
    if a and b:
        assert guard(a,0) & guard(b,1)
    assert guard(a,0) & guard(a,1) == (a | a<<4)
print('two-bit threshold predicates',len(functions),'legal guarded steps checked',n)

w = 256
k = 8*w*(w-1).bit_length()
n = k+1
L = 40*w*n*k
m0 = (k+2)*(L+n*L**2+w*n**2*L**2+n*L)
m = 900*m0
d = (3*k+1)*L**3
assert d <= 120*m0
assert 4*10500*m + 3*d+10 < 2**(w-3)
B = 2**(10*k)
assert (180*m+1)*2**(4*k+21) < B
assert (180*m+1)*(d*(180*m+2)+1) < 2**(k//2)
print('w=256, conservative length below 2^%d vs cutoff 2^%d' %
      ((4*10500*m+3*d+10).bit_length(),w-3))
