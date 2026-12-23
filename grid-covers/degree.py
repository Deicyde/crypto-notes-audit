"""Exact finite checks of the digit and matrix-term arguments in Degree.md."""
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def digit_sum(b,q):
    n = 0
    while b:
        b,r = divmod(b,q)
        n += r
    return n


def deficit_table(h,along,across,s):
    q = h*h
    d = 2*h
    assert 2*along*q**s == d*across
    for i in range(6):
        for shift,degree in product(range(2),range(3)):
            a = degree*along*q**(i+s)
            b = across*q**(i+shift)
            delta = d*b-a
            if (shift,degree) == (0,2):
                assert delta == 0
            else:
                assert delta >= along
            assert digit_sum(b,q) == across <= h


def multiply(A,B,p):
    # Two-by-two matrices, flattened in row order.
    return tuple(sum(A[2*i+l]*B[2*l+j] for l in range(2)) % p
                 for i,j in product(range(2),repeat=2))


I = (1,0,0,1)
E = (0,1,0,0)
F = (0,0,1,0)
O = (0,0,0,0)


def entry_products(p,h,along,across,s,first,second,length=5):
    # Ignore signs, since the test only needs products to be zero or nonzero.
    # A common z-power may be omitted for the same reason.
    q = h*h
    EF,FE = multiply(first,second,p),multiply(second,first,p)
    comm = tuple((x-y)%p for x,y in zip(EF,FE))
    top = multiply(EF,first,p)
    assert multiply(top,top,p) == O
    count = 0
    for sequence in product(range(7),repeat=length):
        paid = free = a = b = 0
        M = I
        for i,w in enumerate(sequence):
            if not w:
                continue
            shift,degree = divmod(w-1,3)
            x = degree*along*q**(i+s)
            y = across*q**(i+shift)
            if 2*h*y == x:
                free += 1
            else:
                paid += 1
            a += x
            b += y
            M = multiply((second,comm,top)[degree],M,p)
        if M == O:
            continue
        assert free <= paid+1
        assert 2*h*b-a >= along*paid
        assert digit_sum(b,q) <= h*(paid+free)
        count += 1
    return count


for p,h in [(2,8),(3,9),(2,16),(5,25),(3,27),(7,49)]:
    q = h*h
    counts = []
    for e,f,s,U,V in [(h,1,0,E,F),(1,h,1,F,E)]:
        deficit_table(h,e,f,s)
        counts.append(entry_products(p,h,e,f,s,U,V))
    for D in [0,1,2,3,7,17,63,257]:
        k = 4*h*D+1
        assert k*(q-1)-h*D > 3*h*D
        # Complement identity in every position of small cutoffs.
        for length in range(1,6):
            P = q**length
            for gap in {0,1,max(0,min(P,h*D)-1),P//2,P-1}:
                assert digit_sum(P-1-gap,q)+digit_sum(gap,q) == length*(q-1)
    assert q-2*(2*h) >= 2*h+1
    assert (q//p < 4*h) == ((p,h) == (3,9))
    print(f"p={p}, h={h}, nonzero 5-factor choices by direction={counts}, "
          f"d={2*h}, trace mask fits={q//p >= 4*h}")
print("All deficit, product, digit, and mask checks passed.")
