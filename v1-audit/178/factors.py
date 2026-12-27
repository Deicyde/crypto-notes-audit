"""Small exact checks of Note 178's parameter, independent of the polytime algorithms."""
from math import factorial

if not __debug__:
    raise RuntimeError("Run without -O")


def mul(a,b):
    return tuple(a[i] for i in b)


def inv(a):
    r = list(a)
    for i,j in enumerate(a):
        r[j] = i
    return tuple(r)


def cycle(n,*points):
    p = list(range(n))
    for a,b in zip(points, points[1:]+points[:1]):
        p[a] = b
    return tuple(p)


def closure(n,gens):
    identity = tuple(range(n))
    group = {identity}
    todo = [identity]
    while todo:
        g = todo.pop()
        for s in gens:
            h = mul(g,s)
            if h not in group:
                group.add(h)
                todo.append(h)
    return group


def prime(p):
    return p >= 2 and all(p % i for i in range(2,p) if i*i <= p)


def check_chain(label, n, levels, expected):
    groups = [closure(n,gs) for gs in levels+[[]]]
    ident = tuple(range(n))
    degrees = []
    for i, (H,K) in enumerate(zip(groups,groups[1:])):
        assert K < H
        assert all(mul(mul(g,k),inv(g)) in K for g in levels[i] for k in K)
        q,rem = divmod(len(H),len(K))
        assert not rem
        abelian = all(mul(mul(x,y),inv(mul(y,x))) in K for x in levels[i] for y in levels[i])
        if abelian:
            assert prime(q)
            degree = q
        else:
            # Our nonabelian examples use just the natural action on five points.
            assert q == len(H) == 60 and K == {ident}
            assert all(g[5:] == ident[5:] for g in H)
            # Every nonidentity element normally generates H, so H is simple.
            for h in H-{ident}:
                conjugates = {mul(mul(g,h),inv(g)) for g in H}
                assert closure(n,conjugates) == H
            degree = 5
        # In each example Lagrange already rules out a smaller faithful action.
        assert factorial(degree-1) % q != 0 and factorial(degree) % q == 0
        degrees.append(degree)
    bound = max([2]+degrees)
    assert bound == expected and bound <= max(n,2)
    print(f"{label}: chain orders={[len(g) for g in groups]}, factor degrees={degrees}, d*={bound}")


check_chain("trivial", 1, [], 2)
swaps = [cycle(6,i,i+1) for i in (0,2,4)]
check_chain("C2 x C2 x C2",6,[swaps,swaps[:2],swaps[:1]],2)
a = cycle(4,0,1,2)
b = cycle(4,1,2,3)
double = mul(cycle(4,0,1),cycle(4,2,3))
double2 = mul(cycle(4,0,2),cycle(4,1,3))
check_chain("S4",4,[[a,b,cycle(4,0,1)],[a,b],[double,double2],[double]],3)
check_chain("C7",7,[[cycle(7,*range(7))]],7)
for n in (5,12):
    A = [cycle(n,0,1,i) for i in range(2,5)]
    if n == 5:
        check_chain("A5",n,[A],5)
    else:
        check_chain("A5 x C7",n,[A+[cycle(n,*range(5,12))],A],7)
