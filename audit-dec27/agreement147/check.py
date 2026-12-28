"""Integer-only tests. Floating point is used just to print percentages."""
from fractions import Fraction
from itertools import product
from math import comb, prod
from functools import lru_cache

def widths(s, d):
    h = min(s, d) - 1
    if not h:
        return ()
    q, r = divmod(s - 1, h)
    return (q+1,) * r + (q,) * (h-r)

def capacity(ws):
    return 2 * prod(w+1 for w in ws)

def build(ws, start):
    # Gate = direct coefficient on every bit, threshold, earlier coefficients.
    gates = []
    place = capacity(ws)
    previous = ()
    for w in ws:
        place //= w+1
        for j in range(1, w+1):
            gates.append((1, start + j*place, previous))
        previous += (-place,)*w
    assert place == 2
    if start % 2:
        gates.append((-1, -start, tuple(-x for x in previous)))
    else:
        gates.append((1, start+1, previous))
    return gates

def evaluate(gates, weight):
    values = []
    for sign, cutoff, prior in gates:
        assert len(prior) <= len(values)
        values.append(sign*weight + sum(c*b for c,b in zip(prior,values)) >= cutoff)
    return int(values[-1])

@lru_cache(None)
def row(n):
    return tuple(comb(n-1, j) for j in range(n))

def best(n, ws):
    return Fraction(1,2) + Fraction(sum(sorted(row(n),reverse=True)[:capacity(ws)-1]), 2**n)

def signed(n, ws):
    return min(1, Fraction(1,2) + Fraction((capacity(ws)-1)*max(row(n)), 2**n))

def check(n, ws, exhaustive=False):
    m = capacity(ws)
    a = max(0, (n-m+1)//2)
    gates = build(ws,a)
    assert len(gates) == sum(ws)+1
    depths = []
    for sign, _, prior in gates:
        assert abs(sign)*n + sum(map(abs,prior)) <= n+m
        depths.append(1+max([0]+depths[:len(prior)]))
    assert depths[-1] == len(ws)+1
    out = [evaluate(gates,k) for k in range(n+1)]
    assert out == [min(a+m-1,max(a,k)) % 2 for k in range(n+1)]
    score = sum(comb(n,k) for k in range(n+1) if out[k] == k%2)
    if exhaustive:
        assert score == sum(evaluate(gates,sum(x)) == sum(x)%2 for x in product((0,1), repeat=n))
    assert Fraction(score,2**n) == best(n,ws) <= signed(n,ws)
    return Fraction(score,2**n)

def partitions(size,slots,hi):
    yield ()
    if slots > 0:
        for i in range(1,min(size,hi)+1):
            for tail in partitions(size-i,slots-1,i):
                yield (i,)+tail

for s in range(1,24):
    for d in range(1,10):
        assert max(map(capacity,partitions(s-1,d-1,s))) == capacity(widths(s,d))
print("Balanced capacity matched all width partitions for budgets 1..23 and depths 1..9.")
trials = 0
for n in range(2,11):
    for length in range(4):
        for ws in product((1,2,3,4),repeat=length):
            check(n,ws,True)
            trials += 1
print("Exhaustive truth tables matched the formula for",trials,"circuits on 2..10 bits.")
n = 999
goal = Fraction(99,100)
print("n = 999. First size at 99% with shared signs, previous and attained accuracy, unrestricted necessary size")
for d in range(2,8):
    s = next(s for s in range(1,100) if best(n,widths(s,d)) >= goal)
    lo = next(s for s in range(1,100) if signed(n,widths(s,d)) >= goal)
    below = check(n,widths(s-1,d))
    attained = check(n,widths(s,d))
    assert below < goal <= attained and lo <= s
    print(f"d={d}  s={s}  {float(below):.10%}  {float(attained):.10%}  unrestricted s>={lo}")
assert capacity(widths(21,4)) <= n < capacity(widths(22,4))
assert check(n,widths(22,4)) == 1
assert 100*sum(comb(999,k) for k in range(452,548)) >= 99*2**999
assert 100*sum(comb(998,k) for k in range(464,535)) < 49*2**999
assert 100*35*comb(998,499) < 49*2**999
print("Depth four exact construction matched at every weight. Capacities with 21 and 22 gates:",
      capacity(widths(21,4)),capacity(widths(22,4)))
print(f"Six gates at depth four, unrestricted upper bound {float(signed(n,widths(6,4))):.10%}.")
print(f"Nine gates, strict band alone {sum(comb(n,k) for k in range(452,548))/2**n:.10%}.")
