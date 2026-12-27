"""Integer checks of the shifted-count inequalities in Growth.md."""
from indices import Counts, lift
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def step(pair, q, M, extras):
    return lift(Counts(*pair), q, M, extras)[:2]


def two(z, q, M, extras):
    return step(step(z,q,M,extras), q,M,extras)


def row_bound(q,M):
    K = 10*M*q + 1
    return max(i-q*K for i in step((1,1),q,M,False))


def check_ratio(a,b,c,d):
    # a+1 >= (c/d) (b+1)
    assert all(d*(x+1) >= c*(y+1) for x,y in zip(a,b))


cnt = 0
for q,M in product((1,2,3,5), (1,2,4)):
    K = 10*M*q+1
    R = row_bound(q,M)
    for v,c in product(range(9),repeat=2):
        if v+c == 0:
            continue
        x = (v,c)
        check_ratio(two(x,q,M,True),two(x,q,M,False),R*R+q*K,R*R)
        for factor in (1,2,5):
            y = tuple(factor*(i+1)-1 for i in x)
            for ext in (False,True):
                check_ratio(step(y,q,M,ext),step(x,q,M,ext),factor,1)
        cnt += 1
print(f"Checked {cnt} nonzero seeds with parameter choices, including both coordinate axes.")
for n,k in ((2,1),(3,2),(4,4)):
    h = 8*n
    D = k*h
    q,M = D*h,2**14*D
    K = 10*M*q+1
    R = row_bound(q,M)
    x = y = (q*q+q*(q+1), q+q**3+q*(q+2))
    for d in range(31):
        p = step(x,k,2**14*k,False)
        l = step(y,k,2**14*k,True)
        assert l[1]*(R*R)**(d//2) >= p[1]*(R*R+q*K)**(d//2)
        assert (l[1] == p[1]) == (d == 0)
        x = step(x,q,M,False)
        y = step(y,q,M,True)
    print(f"n={n}, k={k}, d=0,...,30: exact final count bound holds")
