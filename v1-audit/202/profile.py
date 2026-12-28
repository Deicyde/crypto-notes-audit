"""Exact finite arithmetic for Theorem 1.1 at its long-code cutoff."""
from fractions import Fraction as F
from math import comb, isqrt
from itertools import combinations

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

def prime(a):
    return a > 1 and all(a % j for j in range(2, isqrt(a)+1))

t, aux, q = 1080, 1447, 1_000_000_007
assert prime(q) and prime(aux)
n, k, eps = t*t, 3, F(120,t)
assert n == (120/eps)**2 and 0 < eps < 1-F(k,n) and q >= 10**(t//120)
assert t%120 == 0
m = 4*t//3
assert m < aux and 4*m*aux < q
B = n-k-120*t
A = B+m//2
P = n-A
assert P >= m and q >= A >= comb(m,2)
print('n',n,'k',k,'epsilon',eps,'q',q,'first branch cap',eps*n/60,'long branch cap',t)
print('messages',m,'active',A,'repeated third-coordinate positions',P,'B',B)
u = [i + 2*m*(i*i % aux) for i in range(m)]
assert len(set(u)) == m
# Check every repeated value in the active columns of the parabola list.
# One bit per possible sum. Active fillers above the maximum cannot be sums.
seen = bytearray(2*max(u)+1)
counts = [0]*m
for i,j in combinations(range(m),2):
    x,y = u[i],u[j]
    s = x+y
    assert s < q and not seen[s]
    seen[s] = 1
    assert (x*x-s*x)%q == (y*y-s*y)%q
    counts[i] += 1
    counts[j] += 1
assert sum(seen)==comb(m,2)
assert counts == [m-1]*m
extra = A-comb(m,2)
assert len(seen)+extra <= q
print('distinct pair slopes',sum(seen),'extra active slopes',extra)
# Actual total distances at the best centers. The proof in README.md and the
# incidence lemma certify optimality against arbitrary messages, including
# ones outside this list.
for h in range(2,m+1):
    D = (h-1)*A - comb(h,2)
    assert 2*D == (h-1)*(2*B+m-h)
    assert (D > (h-1)*B) == (h < m)
    assert D < (h-1)*(B+t)
    if h in (2,t+1,m-1,m):
        print('L',h-1,'minimum total distance',D,'margin per L',F(D,h-1)-B)
assert (m-1)*P + comb(m,2) == (m-1)*(n-B)
# Any choice of two singleton parts has these same four counts. Vary
# the partition, not the received word. Check the product exponents.
types = (P,1,2*(m-2),A-1-2*(m-2))
assert min(types) >= 0 and sum(types) == n
assert types[3] == extra + comb(m-2,2)
power = 2*P+1+2*(m-2)
assert power - 2*(n-B) == m-3
for rho_n in (n-B,n-B-t):
    rho = F(rho_n,n)
    for theta in (F(1),rho/(1-rho)):
        gain = q*theta**2
        assert gain > 2*m*m
        # tau^n < gain^rho_n because theta^rho < 1+theta.
        assert gain**(power-2*rho_n) > (m-2)**(2*(m-2))
        if rho_n == n-B-t:
            assert P+1 > rho_n
print('root counts (all, two singletons, singleton with large part, none)',types)
print('two gains at both gaps checked, excess exponent at original gap',m-3)
# Check the exact probability-base comparison, with no real powers.
assert 16*916**60 < 10**59*100**60
assert t-(eps-F(1,t))*n == -F(59,60)*eps*n
print('numeric probability comparison passed')

# A code that passes every requested test and fails the stronger premise.
A2 = B+t//2
P2 = (n-A2)//2
assert 4*t <= P2
assert A2 < B+t
assert (2*t-1)*A2 > 2*t*B
print('second code active',A2,'x and z copies',P2,n-A2-P2)
print('minimum at 2t words exceeds 2t times B by',(2*t-1)*A2-2*t*B)

# Independent small models. For every list take the most common value in
# each position. This minimizes distance over all centers exactly.
from itertools import product
def minimize(columns,h):
    def cost(words):
        return sum(h-max(c.count(z) for z in set(c)) for c in zip(*words))
    return min(map(cost, combinations(columns,h)))

def small():
    q0 = 5
    msgs = list(product(range(q0),repeat=3))
    active = {m:tuple((y-s*x+s*s*z)%q0 for s in range(q0)) for m in msgs
              for x,y,z in (m,)}
    assert len(set(active.values())) == q0**3
    for h in (2,3):
        first = [active[v]+(v[2],)*3 for v in msgs]
        second = [active[v]+(v[0],)*6+(v[2],)*6 for v in msgs]
        d1,d2 = minimize(first,h),minimize(second,h)
        assert d1 == (h-1)*q0-comb(h,2) and d2 == (h-1)*q0
        print('field',q0,'words',h,'lists per code',comb(len(msgs),h),'minima',d1,d2)
small()
