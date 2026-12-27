"""Check the exact cost products of Note 219 with binary integer arithmetic."""
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

def levels(a):
    return isqrt((a-1)//6)+1

def cost(r,d):
    return ((1 << (6*r+49))*r**6)**(5*r)*d**5

def check(d,n):
    assert n>=d>=1
    A,X = d.bit_length(),n.bit_length()
    R = levels(A)
    best,chosen = [1],[1]
    for x in range(1,X+1):
        b = n >> (X-x)
        m = min(d,b)
        a = m.bit_length()
        r = levels(a)
        assert a == min(A,x) and 1 <= r <= x
        chosen.append(cost(r,m)*chosen[x-r])
        # Larger jumps beyond x cost more and still leave zero.
        optimum = chosen[-1]
        for s in range(1,x+1):
            if 30*s*s+245*s >= optimum.bit_length():
                break
            assert (b >> s) == n >> (X-x+s)
            optimum = min(optimum,cost(s,m)*best[x-s])
        best.append(optimum)
        # Use floor or ceiling bounds on log2. Compare the radical by squaring.
        target = 600*a*(3*x-a)**2
        denom = a**(15*x)
        lo = (best[-1]//denom).bit_length()-1-160*x
        assert lo >= 0 and (3*lo)**2 >= target
        hi = ((chosen[-1]-1)//denom).bit_length()-325*x
        assert hi <= 0 or (3*hi)**2 <= target
        assert best[-1] <= chosen[-1]
    return tuple(v.bit_length()-1 for v in
                 (best[-1],chosen[-1],cost(R,d)**((X+R-1)//R)))

pairs = [(d,n) for n in range(1,65) for d in range(1,n+1)]
for d,n in pairs:
    check(d,n)
print(len(pairs),"pairs with 1 <= d <= n <= 64 passed")
print("d n floor(log2(product)) for optimal, adaptive, fixed binary-length schedules")
for k,j in [(6,7),(24,25),(54,55),(96,97),(24,96)]:
    for delta in (-1,0,1):
        result = check(2**k+delta,2**j+delta)
        print(f"2^{k}{delta:+} 2^{j}{delta:+}",*result)
