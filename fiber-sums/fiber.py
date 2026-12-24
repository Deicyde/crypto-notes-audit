"""Test the two weight conditions in Fiber.md using formal polynomial expansion."""
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def put(poly, mon, val, p):
    value = (poly.get(mon,0)+val) % p
    if value:
        poly[mon] = value
    else:
        poly.pop(mon, None)


def polynomial(p,h):
    result = {}
    if p>2:
        put(result,(0,h-1),1,p)
        for j in range(1,h-1):
            k = (h-3)//2 if j==(h+1)//2 else 0
            for t in (0,1):
                put(result,(0,h*j+k+t),comb(h-2,j)*(-1)**k,p)
    else:
        for r in range(1,2*h):
            j=(4-r)*(h//4) if r<4 else 0
            put(result,(r*h//2,j),1,p)
    return result


def verify(p,h):
    q = h*h
    P = polynomial(p,h)
    lower = 2*h-1 if p==2 else 2*h-2
    cw = [(i+2*j)%(q-1) for i,j in P]
    assert min(cw)>=lower
    # In odd characteristic use C=T-1, W=Z-1. In characteristic two use D=B-1, W=Z-1.
    out = {}
    for (i,j),a in P.items():
        for r in range(i+1):
            c1 = comb(i,r)*(-1)**(i-r) % p
            if not c1:
                continue
            for s in range(j+1):
                c2 = comb(j,s)*(-1)**(j-s) % p
                if c2:
                    put(out,(r,s),a*c1*c2,p)
    assert out.pop((0,0))==1
    rw = [h*((2 if p==2 else 1)*r+s)%(q-1) for r,s in out]
    assert min(rw)>=lower
    print(f"p={p}, h={h}: {len(P)} column terms and {len(out)} nonconstant row terms, minimum weights {min(cw)}, {min(rw)}")


for prime,h in [(2,8),(2,16),(2,32),(3,9),(3,27),(5,25),(7,49)]:
    verify(prime,h)
