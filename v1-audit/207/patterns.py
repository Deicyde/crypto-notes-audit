"""Integer checks of the output identities, vote constants and shared inputs."""
from fractions import Fraction as Q
from math import comb
from itertools import product
if not __debug__:
    raise RuntimeError("Assertions are required.")


def walsh(values):
    a = list(values)
    n = len(a)
    assert n & (n - 1) == 0
    width = 1
    while width < n:
        for base in range(0, n, 2 * width):
            for i in range(base, base + width):
                j = i + width
                a[i], a[j] = a[i]+a[j], a[i]-a[j]
        width *= 2
    return a


count = 0
for k in range(9):
    N = 1 << k
    for target in range(N):
        table = [1-2*(x == target) for x in range(N)]
        coeff = walsh(table)
        assert walsh(coeff) == [N*t for t in table]
        assert sum(map(abs, coeff)) == (3*N-4 if k else 1)
        assert coeff == [N*(i == 0)-2*(-1)**((i & target).bit_count())
                         for i in range(N)]
        count += 1
print(count, "signed input patterns, including the nullary gate")

for m in range(9):
    k, B = 2*m, 1 << m
    N = B*B
    vote = [1-2*(x.bit_count() > m) for x in range(N)]
    coeff = walsh(vote)
    assert sum(c*c for c in coeff) == N*N
    assert sum(map(abs, coeff)) <= B*N
    assert walsh(coeff) == [t*N for t in vote]
    # Count outcomes for each truth bit, including ties against one.
    trials = 32**k
    for bit in (0, 1):
        err = sum(comb(k, i)*31**(k-i) for i in range(m+1-bit, k+1))
        assert 2*err*B**3 <= 2*trials
    print(f"{k:2d} votes, mass {Q(sum(map(abs, coeff)),N)}, bound {B}")

# One OR of three inputs and one top AND on any signed list of wires.
# Wires may repeat the OR, raw inputs, and constants. With
# s=2 the internal parameter is 6 and rejection probability is 1/64.
# Six independent parity masks on three inputs give 8**6 equally likely
# possibilities. Count these by the exact number of masks that vanish.
seen = 0
for x in range(8):
    masks = sum((x & i).bit_count() % 2 == 0 for i in range(8))
    lost = masks**6 if x else 0
    assert 64*lost == (8**6 if x else 0)
    # Signed wires are indexed by (source index, flip).
    fixed = [(x >> i) & 1 for i in range(3)] + [0,1]
    def value(word, bottom):
        fields = fixed+[bottom]
        return sum((fields[j//2] ^ (j % 2)) << i for i,j in enumerate(word))
    for k in range(5):
        table = [1-2*(j == (1 << k)-1) for j in range(1 << k)]
        # A linear test cannot disagree unless its whole argument tuple does.
        for word in product(range(12), repeat=k):
            real, fake = value(word,int(x != 0)), value(word,0)
            changes = real ^ fake
            assert (changes != 0) == (bool(x) and any(j//2 == 5 for j in word))
            # The number of masks with odd intersection with the changes
            # equals half the masks when there is at least one change.
            assert sum((mask & changes).bit_count()%2 for mask in range(1<<k)) == (
                (1 << k)//2 if changes else 0)
            assert 32*lost*(real != fake) <= 8**6
            assert table[real] == 1-2*all((real >> j)&1 for j in range(k))
            seen += 1
print(seen, "input and signed wire-list pairs with a shared lower gate")


# A depth-one AND/OR is constant or tests an assignment on some subset.
# Up to a final sign an XOR is the parity of a subset. Use 1 + w + w^2 = 0.
def square(values):
    p = [0,0,0]
    for x,s in enumerate(values):
        p[x.bit_count()%3] += s
    a,b = p[0]-p[2],p[1]-p[2]
    return a*a-a*b+b*b


cases = 0
for n in range(8):
    N = 1 << n
    best = 0
    for mask in range(N):
        best = max(best,square([(-1)**((x & mask).bit_count()) for x in range(N)]))
        cases += 1
        target = mask
        while True:
            best = max(best,square([1-2*((x & mask) == target) for x in range(N)]))
            cases += 1
            if not target:
                break
            target = (target-1) & mask
    assert best == 3**n
print(cases, "depth-one subset and assignment tests through seven variables")
