"""Verify the window example with exact integer and rational arithmetic."""
from fractions import Fraction as Q
from math import comb
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def support(t, start, w):
    # An even cycle has 2(t-1) vertices. The base is always present.
    assert 0 <= start < start + w <= t
    if w == t:
        return 2*t-1
    if start == 0 or start + w == t:
        return 2*w+1
    return 2*w+3


tested = 0
for t in range(3, 48):
    size = 2*(t-1)
    labels = [set() for _ in range(t)]
    for i in range(size):
        labels[min(i, size-i)].update([-1, (i-1) % size, i])
    for start in range(t):
        union = set()
        for end in range(start, t):
            union |= labels[end]
            assert len(union) == support(t, start, end-start+1)
            tested += 1
print(f"{tested} intervals checked by explicit enumeration on even polygons")

# ln 2 = 2 atanh(1/3). Bound the omitted tail by a geometric series.
k = 128
low = 2*sum(Q(1, (2*j+1)*3**(2*j+1)) for j in range(k))
high = low + Q(2, (2*k+1)*3**(2*k+1))*Q(9,8)


def steps(log2):
    ell = 10*log2
    q = 6*ell*256
    return 256*5*ell*q*256**3


p, upper = steps(low), steps(high)
t = (2**55)**5 * 3**5
n = 2*t-1
assert (4*upper+4)**5 <= t
nodes = [(0, t, 1)]
print(f"M(1,3) = {t}")
for i in range(1,6):
    new = []
    widths = set()
    for start, length, j in nodes:
        assert length >= (4*upper+4)**(6-i)
        w = length // (2*upper+2)
        assert w == length // (2*p+2)
        assert w > 0 and 2*w <= length <= w*(4*p+4)
        for a, level in [(start, 0), (start+length-w, j)]:
            u = support(t,a,w)
            assert 256*u <= n
            widths.add(w)
            new.append((a,w,level))
    assert len(widths) == 1
    nodes = new
    print(f"round {i}, exact width {w}")
assert len(nodes) == 32 and len({a for a,_,_ in nodes}) == 32
assert all(support(t,a,w)*2 <= n for a,w,_ in nodes)
assert sum(j == 0 for _,_,j in nodes) == 31
print("32 distinct leaves containing the base, 31 at level zero, no support failures")
print("Leaf support frequencies:", dict(sorted(Counter(support(t,a,w) for a,w,_ in nodes).items())))

# An independent forward calculation, in fractions of the population.
# At each positive level use the full exception allowance, even if this
# exceeds that level's population. This is a linear upper envelope only.
for r in range(1,65):
    N = 5*r
    rho = Q(1,64*r*4**r)
    vec = [Q(0)]*r+[Q(1),Q(0)]
    for i in range(1,N+1):
        # With a full allowance at each level the two changes at every
        # intermediate level cancel, leaving just the change at the top.
        vec = [Q(0)]+[(vec[j]+vec[j+1])/2 for j in range(1,r+1)]+[Q(0)]
        vec[r] += 2*i*rho
    scaled = 2**r*(sum(vec)+2*(N+1)*rho)
    tail = lambda m: Q(sum(comb(m,j) for j in range(r)), 2**m)
    expected = 2**r*(tail(N)+sum(2*i*rho*tail(N-i) for i in range(1,N+1))+2*(N+1)*rho)
    assert scaled == expected <= Q(289,1024)
    if r <= 4:
        print(f"r={r}, normalized support bound {scaled}")
print("Forward calculation and binomial accounting agree for r=1..64")
