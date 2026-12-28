from itertools import permutations, product
from collections import Counter
from fractions import Fraction as Q

m = 12
L = m + 2
def fw(x):
    H,j,k,*c = x
    on = all(c)
    a = 1-(j if H else k) if on else 1-H
    return a,(1, H*on, (1-H)*on) + (1,)*m

cube = list(product(range(2),repeat=m+3))
assert sum(fw(x)[0] for x in cube)*2 == len(cube)
# A unit weight in every selector position makes it sufficient to test
# other points with the same selectors. Enumerate those eight possibilities.
weights = Counter()
for x in cube:
    a,w = fw(x)
    assert sum(w)<=L
    weights.update(i for i,b in enumerate(w) if b)
    for y in product(range(2),repeat=3):
        b,_ = fw(y+x[3:])
        assert abs(a-b) <= sum(w[i] for i in range(3) if x[i]!=y[i])
price = [24*L*Q(weights[i],len(cube)) for i in range(m+3)]
assert price == [336,Q(21,512),Q(21,512)]+[336]*m
def triple(s): return tuple(int(i) for i in f'{s:03b}')+(1,)*m
A = [s for s in range(8) if fw(triple(s))[0]]
assert A==[0,2,4,5]
good = []
for s in A:
    x,w = fw(triple(s))
    y,v = fw(triple(s^7))
    if not y and sum(w[i] for i in range(m+3) if v[i]>price[i]) <= Q(1,6):
        good.append(s)
assert good == [0,4]
terms = Counter()
for perm in permutations(range(4)):
    powers = tuple(sum(triple(s)[i]==triple(A[t])[i] for s,t in zip(A,perm)) for i in range(3))
    sign = (-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))
    terms[powers] += sign
def cost(p): return sum(a*b for a,b in zip(p,price))
least = min(map(cost,terms))
surviving = min(cost(p) for p in terms if terms[p])
assert least==4*price[1]<1 and surviving==2*sum(price[:3])
assert all(p[0]>=2 for p in terms if terms[p])
print('certified points',len(cube),'good core masks',good,'prices',*price[:3])
print('per selector copy: least permutation',least,'required',1,'lowest surviving',surviving)
print('signed coefficients',sorted((p,v) for p,v in terms.items() if v))
