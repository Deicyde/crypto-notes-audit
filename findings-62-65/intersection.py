"""Independent sparse calculation. Intersect the row and column spaces directly."""
if not __debug__:
    raise RuntimeError('Run without Python optimization.')


def field_power(n):
    # X^64 = X, including at zero.
    while n >= 64:
        n -= 63
    return n


def column(a,b,c):
    # Expand X^a Y^b (W + X^8 Y)^c by multiplying Frobenius factors.
    terms = {(a,b,0)}
    for i in (1,2,4,8,16,32):
        if c & i:
            terms = ({(x,y,w+i) for x,y,w in terms}
                     ^ {(field_power(x+8*i),field_power(y+i),w) for x,y,w in terms})
    return {(x*64+y)*64+w for x,y,w in terms}


def check(d):
    # Record the value from the column side on x=y=0 alongside the
    # vector used to enforce equality of the two descriptions.
    pivot = {}
    image = {}
    dimension = 0
    for x in range(d+1):
        for y in range(64):
            for w in range(64):
                i = (x*64+y)*64+w
                pivot[i] = ({i},0)
    for x in range(64):
        for y in range(d+1):
            for w in range(64):
                v = column(x,y,w)
                value = (1 << w) if x == y == 0 else 0
                while v:
                    i = min(v)
                    if i not in pivot:
                        pivot[i] = (v,value)
                        break
                    u,other = pivot[i]
                    v ^= u
                    value ^= other
                if not v:
                    dimension += 1
                    while value:
                        b = value & -value
                        if b not in image:
                            image[b] = value
                            break
                        value ^= image[b]
    assert dimension == 2*(d+1)*64**2-len(pivot)
    return dimension,len(image),len(pivot)


for bound,expected in [(6,(784,49)),(7,(1297,64)),(16,(12489,64))]:
    n,r,t = check(bound)
    assert (n,r) == expected
    print(f'd={bound}, joint map rank={t}, intersection dimension={n}, origin rank={r}')
