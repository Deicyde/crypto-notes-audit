"""Moment certificates in characteristic two, with arbitrary cap in the stated range."""
from math import comb

if not __debug__:
    raise RuntimeError("Assertions are required")


def binomial_indices(n):
    """k with odd binomial(n,k), enumerated by the submasks of n."""
    k = n
    while True:
        yield k
        if not k:
            break
        k = (k-1)&n


def check(h, s, tests):
    q = h*h
    n, cap = q-1, 2*h-1+s
    cases = 0
    for terms, shifts in tests:
        assert min((i+2*j)%n for i,j in terms) > cap
        row = set()
        for i,j in terms:
            row ^= {(a,k) for a in binomial_indices(i) for k in binomial_indices(j)}
        assert (0,0) in row
        row.remove((0,0))
        for e in shifts:
            assert s<e<=cap
            assert min((h*(2*a+k)+e)%n for a,k in row) > cap
            cases += 1
    for i in range(s+1,cap+1):
        assert any(e<=i and comb(i,e)%2 for terms,shifts in tests for e in shifts)
    return cases


first = [(r*4,(4-r)*2 if r<4 else 0) for r in range(1,16)]
print("h=8, cap=15, tests:", check(8,0,[(first,[1,2,4,8])]))
last = {
    3: [(0,9), (0,10), (4,7), (8,6), (8,8), (8,9), (12,3), (16,2),
        (16,8), (16,9), (20,1), (24,0), (24,8), (24,9), (28,1), (32,0),
        (36,0), (40,0), (44,0), (48,0), (52,0), (56,0), (60,0)],
    4: [(8,6), (16,2), (24,0), (32,0), (40,0), (48,0), (56,0)],
    8: [(8,6), (32,0), (40,0)],
    16: [(8,5)],
}
print("h=8, cap=17, tests:", check(8,2,[(v,[e]) for e,v in last.items()]))
for h in (16,32,64,128):
    count = 0
    for s in range(h//4+1):
        t = 2
        while 2*t<s:
            t *= 2
        assert t<=h//8
        terms = [(r*h//2, (4-r)*h//4+t if r<=4 else 0) for r in range(1,2*h)]
        tests = [(terms, range(s+1,h+1))]
        if s:
            tests.append(([(0,h*h//4)], [2*h]))
        count += check(h,s,tests)
    print(f"h={h}, caps {2*h-1} through {2*h-1+h//4}, tests: {count}")
