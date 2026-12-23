"""Eliminate the actual degree constraints at m=2, j=3 over the prime field."""
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def multiply(left, right, p, q):
    """Multiply polynomials as functions, using Z^q=Z."""
    result = {}
    for a, v in left.items():
        for b, w in right.items():
            s = a+b
            if s >= q:
                s -= q-1
            result[s] = (result.get(s, 0)+v*w) % p
    return {s:v for s,v in result.items() if v}


def dimension(p, h, b):
    q = h*h
    Q = q//p
    # The r-th power of trace(X) multiplied by each X^i.
    trace = {}
    j = 1
    while j <= Q:
        trace[j] = 1
        j *= p
    shifts = [[{i:1} for i in range(q)]]
    for _ in range(p-1):
        shifts.append([multiply(g, trace, p, q) for g in shifts[-1]])
    # The column coordinates are x,y,c. The row coordinates are x,y,t,
    # c=t-trace(x)trace(y). Each column-compatible monomial goes to the
    # obstruction given by row coefficients with x-degree strictly above b.
    pivots = {}
    for r in range(p):
        for i in range(q):
            for k in range(b+1):
                vector = {}
                for s in range(r+1):
                    factor = (-1)**s*comb(r, s)
                    for a, u in shifts[s][i].items():
                        if a <= b:
                            continue
                        for e, v in shifts[s][k].items():
                            key = ((r-s)*q+a)*q+e
                            vector[key] = factor*u*v % p
                while vector:
                    key = max(vector)
                    if key not in pivots:
                        scale = pow(vector[key], -1, p)
                        pivots[key] = {k0:scale*w % p for k0,w in vector.items()}
                        break
                    scale = vector[key]
                    for idx,w in pivots[key].items():
                        v = (vector.get(idx,0)-scale*w) % p
                        if v:
                            vector[idx] = v
                        else:
                            vector.pop(idx,None)
    return p*q*(b+1)-len(pivots)


def formula(p, h, b):
    q = h*h
    Q = q//p
    if b < Q:
        return (b+1)**2
    if b >= q-Q-1:
        return p*q*(2*(b+1)-q)+(q-1-b)**2
    assert p == 3
    a = b-Q+1
    return 10*a*a+6*a*(Q-a)+(Q-a)**2


for p,h in [(2,8),(3,9)]:
    q = h*h
    Q = q//p
    degrees = range(q)
    for b in degrees:
        actual = dimension(p,h,b)
        assert actual == formula(p,h,b)
        if b in {0, 2*h, Q-1, Q, Q+1, (q-2)//2, q-Q-2, q-Q-1, q-Q, q-2, q-1}:
            print(f"q={q} m=2 j=3 points={p*q*q} degree={b} dimension={actual} extra={actual-(b+1)**2}")
    for b in range(q):
        low = formula(p,h,q-2-b) if b<q-1 else 0
        assert formula(p,h,b)-low == p*q*(2*(b+1)-q)
    print(f"Elimination and duality checked for all {q} degree caps.")
