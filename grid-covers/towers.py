"""Exact finite tests for Towers.md. No numerical approximations or third-party packages."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def identity(n):
    return tuple(range(n))


def turn(n):
    return tuple((i+1)%n for i in range(n))


def validate(action):
    n = len(action[0])
    assert all(sorted(P)==list(range(n)) for P in action)
    return n


def components(action):
    n = validate(action)
    unseen = set(range(n))
    for root in range(n):
        if root not in unseen:
            continue
        unseen.remove(root)
        queue = [root]
        for x in queue:
            for P in action:
                if P[x] in unseen:
                    queue.append(P[x])
                    unseen.remove(P[x])
        yield queue


def ncycles(P):
    return sum(1 for _ in components((P,)))


def normalized(action,p):
    # Actual Setting.ofPrime matrix. Each listed permutation moves a different
    # diagonal rectangle. The others are identity. Clean lines determine a
    # bivariate polynomial on each sheet. The changed evaluations can be chosen
    # independently, so a generator costs n minus its number of cycles.
    n = validate(action)
    h = p**3
    k = 2*h+1
    assert len(action) <= k and h*h-len(action) >= k
    return F(k*k*n-sum(n-ncycles(P) for P in action),n)


def cross(action,B):
    assert len(action)==len(B)
    n,m = validate(action),validate(B)
    return tuple(tuple(m*P[x]+Q[y] for x,y in product(range(n),range(m)))
                 for P,Q in zip(action,B))


def component_checks(action,B,p):
    A = cross(action,B)
    mean = normalized(A,p)
    parts = list(components(A))
    assert len({len(C) for C in parts}) == 1
    # The finite normal quotient B here is cyclic and its shifts commute with
    # all its generator permutations. They transport the first component onto each.
    m = validate(B)
    first = parts[0]
    shifts = {frozenset(m*(x//m)+(x%m+j)%m for x in first) for j in range(m)}
    assert shifts=={frozenset(C) for C in parts}
    for C in parts:
        idx = {x:i for i,x in enumerate(C)}
        sub = tuple(tuple(idx[P[x]] for x in C) for P in A)
        assert normalized(sub,p)==mean
    return mean


def step(T,p,g,basepoint,base_size,value=1):
    # T lies over a fixed U of base_size sheets. Projection is reduction modulo
    # base_size. One edge of U changes even after previous steps of T -> U.
    n = validate(T)
    new = tuple(tuple(P[x]+n*((b+value*int(i==g and x%base_size==basepoint))%p)
                for b,x in product(range(p),range(n))) for i,P in enumerate(T))
    assert len(list(components(new)))==1
    for i,P in enumerate(new):
        changed = 0
        for x,y in enumerate(P):
            assert y%n==T[i][x%n]
            assert P[(x+n)%(p*n)]==(y+n)%(p*n)  # deck shift on this step
            changed += int(y//n != x//n)
        assert F(changed,p*n)==(F(1,base_size) if i==g else 0)
    return new


def sparse(p):
    D = p*p
    U = (turn(D),identity(D))
    T = U
    # A character supported on the wrapping x-edge and two y-loops of U.
    terms = [(1,0,1),(1,1,-1),(0,D-1,1)]
    products = [(turn(p**k),identity(p**k)) for k in range(3)]
    products += [(identity(p),turn(p)),(turn(p),turn(p))]
    values = [normalized(T,p)]
    count = 0
    for g,u,v in terms:
        V = step(T,p,g,u,D,v)
        assert 0 <= normalized(T,p)-normalized(V,p) <= F(1,D)
        values.append(normalized(V,p))
        for B in products:
            before = component_checks(T,B,p)
            after = component_checks(V,B,p)
            assert 0<=before-after<=F(1,D)
            count += 1
        T = V

    def merge(x):
        return x%D+D*(sum(x//(D*p**i)%p for i in range(len(terms)))%p)

    # All component characters zero implies the sum character zero. Verify
    # that the final action factors onto the cover for that sum character.
    assert {merge(x) for x in range(len(T[0]))} == set(range(D*p))
    for x in range(len(T[0])):
        for g in range(2):
            delta=sum(v for i,u,v in terms if i==g and x%D==u)
            assert merge(T[g][x])==U[g][x%D]+D*((merge(x)//D+delta)%p)
    print(f"p={p}, sparse-step nullities:",", ".join(str(v) for v in values))
    print(f"  {count} product comparisons with cyclic quotients, bound 1/{D}, sum-character cover verified.")


def irregular(p):
    # Two retained transitions, each the composite of two regular p-covers.
    T = tuple(identity(1) for _ in range(3))
    sizes = [1]
    for new_generator in (1,2):
        n = validate(T)
        V = step(T,p,0,0,n)
        W = step(V,p,new_generator,0,n*p)
        assert normalized(W,p)<=normalized(V,p)<=normalized(T,p)
        # This generator was identity at every earlier retained stage, yet
        # one point in the fiber over 0 is moved and another fixed.
        for old_size in sizes:
            assert 0%old_size == n%old_size
            assert W[new_generator][0] != 0 and W[new_generator][n] == n
        T = W
        sizes.append(validate(T))
    print(f"p={p}, retained orders {sizes}, all three maps irregular.")


def boundary():
    g,h = (1,2,0,3),turn(4)
    assert len(list(components((g,h))))==1
    group={identity(4)}
    queue=list(group)
    for t in queue:
        for a in (g,h):
            t2=tuple(a[i] for i in t)
            if t2 not in group:
                group.add(t2)
                queue.append(t2)
    assert len(group)==24
    def kernel_size(t):
        return sum(all(x[i]^x[t[i]]^x[t[t[i]]]==0 for i in range(len(t)))
                   for x in product(range(2),repeat=len(t)))
    assert kernel_size(identity(1))==1 and kernel_size(g)==4
    print("Four-sheet boundary example: group order 24, kernel dimensions 0 -> 2 over F_2.")


if __name__=="__main__":
    for prime in (2,3,5):
        sparse(prime)
        irregular(prime)
    boundary()
