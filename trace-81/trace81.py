"""Exact checks for Trace81.md. Python 3 standard library, no random choices."""
from collections import Counter
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


# F_81 = F_3[z]/(z^4 + z + 2). Verify the field via the unit test below.
F = range(81)
digits = [[a//3**k % 3 for k in range(4)] for a in F]


def encode(v):
    return sum(3**i*(c % 3) for i,c in enumerate(v))


def product81(a,b):
    v = [0]*7
    for i,j in product(range(4),repeat=2):
        v[i+j] += digits[a][i]*digits[b][j]
    for k in (6,5,4):
        v[k-3] -= v[k]
        v[k-4] -= 2*v[k]
    return encode(v[:4])


add = [[encode([u+v for u,v in zip(digits[a],digits[b])]) for b in F] for a in F]
neg = [encode([-t for t in digits[a]]) for a in F]
mul = [[product81(a,b) for b in F] for a in F]
assert all(1 in mul[a] for a in range(1,81))
powers = [[1]*81]
for k in range(80):
    powers.append([mul[a][powers[-1][a]] for a in F])


def total(values):
    t = 0
    for a in values:
        t = add[t][a]
    return t


trace = [total(powers[i][a] for i in (1,3,9,27)) for a in F]
assert Counter(trace) == {0:27,1:27,2:27}


def transform():
    residues = [(53+27*i)%80 for i in range(19)]
    assert max(residues)==59 and [i for i,j in enumerate(residues) if j==0]==[1]
    survivors = [(i,j) for i in range(19) for j in (1,3,9,27) if (53+27*i+j)%80==0]
    assert survivors == [(0,27)]
    assert [total(mul[powers[r][a]][trace[a]] for a in range(1,81))
            for r in residues] == [2]+[0]*18
    print("F_81: 80 units, trace fibers of size 27, transformed degrees",residues)
    print("Trace moment survivors (exponent, trace term):",survivors)


def quotient():
    # D_3 has coordinates (x,y,z) in F_3^3 and third-coordinate cocycle xy'.
    def join(a,b):
        x,y,z = a
        X,Y,Z = b
        return (x+X)%3,(y+Y)%3,(z+Z+x*Y)%3

    for r,s in product(range(3),repeat=2):
        word=(0,0,0)
        for letter in [(r,0,0),(0,s,0),(-r,0,0),(0,-s,0)]:
            word=join(word,letter)
        assert word==(0,0,r*s%3)

    # N_3 and D_3 on the rectangle loops. Every pair is attained by
    # composing two loops, including the case of zero first coordinate.
    images = {(mul[powers[9][x]][y],trace[x]*trace[y]%3) for x,y in product(F,repeat=2)}
    generated = {(add[a][b],(u+v)%3) for a,u in images for b,v in images}
    assert generated == set(product(F,range(3)))
    print("m=j=3: all 9 commutators and all 243 pairs of sheet coordinates checked.")


# Formal polynomial keys are (base x, base y, height h, formal X, formal Y).
# Before applying the root, keep both formal exponents THROUGH P, even at zero.
P = 81**2
unit = (0,0,0,0,0)


def update(dictionary,key,c):
    value = (dictionary.get(key,0)+c)%3
    if value:
        dictionary[key] = value
    else:
        dictionary.pop(key,None)


def pow_poly(base,n):
    out = {unit:1}
    while n:
        if n%3:
            terms = {}
            for a,c in out.items():
                for b,e in base.items():
                    key = tuple(i+j for i,j in zip(a,b))
                    if max(key[-2:]) <= P:
                        update(terms,key,c*e)
            out=terms
            n-=1
        else:
            base={tuple(3*i for i in k): c for k,c in base.items()}
            n//=3
    return out


def canonical(i):
    return 1+(i-1)%80 if i else 0


def specialize(polynomial,axis_x=False,axis_y=False):
    result={}
    for (x,y,h,X,Y),c in polynomial.items():
        if axis_x:
            if X != P or x:
                continue
            X=0
        elif X>=P:
            continue
        if axis_y:
            if Y != P or y:
                continue
            Y=0
        elif Y>=P:
            continue
        # At either ordinary coordinate substitute the negative base label.
        key=tuple(map(canonical,(x+X,y+Y,h)))
        update(result,key,c*(-1)**(X+Y))
    return result


def roots():
    # In G/N_3 a point (x,y,h) has h=[z^2]g_11. Multiplying on the
    # right adds the new height plus x^9 times the second step coordinate.
    # After W=B_1 B_0 the height is
    # h+x^9(Y-Y^P)+(X^729-X^(9P))(Y^81-Y^P)+(X^9-X^(9P))(Y-Y^81).
    # Powers X^(9P) exceed the largest exponent retained by either root.
    height={(0,0,1,0,0):1, (9,0,0,0,1):1, (9,0,0,0,P):-1,
            (0,0,0,729,81):1, (0,0,0,729,P):-1,
            (0,0,0,9,1):1, (0,0,0,9,81):-1}
    # Cubing psi = 1-h^80 gives phi = 1-h^240.
    assert P>9*240
    phi={unit:1}
    for k,c in pow_poly(height,240).items():
        update(phi,k,-c)
    # Check the ordinary root against 1-h^8(h-x^9 y)^72.
    reference={(0,0,0):1}
    for (x,y,h,_,_),c in pow_poly({(0,0,1,0,0):1,(9,1,0,0,0):-1},72).items():
        update(reference,tuple(map(canonical,(x,y,h+8))),-c)
    assert specialize(phi) == reference
    assert specialize(phi,True,False) == {(0,9,71):2}
    assert specialize(phi,False,True) == {(9,0,79):1}
    assert not specialize(phi,True,True)
    print(f"m=3, P={P}, deg(phi)=240: ordinary root and all three boundary extractions checked.")


def lines():
    # On a line, vanishing of all 21 moments with powers 0..20 is
    # equivalent to degree <=59. Matrix rows keep h fixed. Columns keep
    # c=h-x^9 y fixed. Use the four independently checked formulas above.
    def check(values):
        for moment in powers[:21]:
            s = 0
            for a,b in zip(moment,values):
                s = add[s][mul[a][b]]
            assert not s

    columns = [[bytearray(81) for _ in F] for _ in F]
    paired=0
    for y,h in product(F,repeat=2):
        row=[]
        for x in F:
            c=add[h][neg[mul[powers[9][x]][y]]]
            if x and y:
                value=add[1][neg[mul[powers[8][h]][powers[72][c]]]]
            elif y:
                value=neg[mul[powers[9][y]][powers[71][h]]]
            elif x:
                value=mul[powers[9][x]][powers[79][h]]
            else:
                value=0
            factor=mul[powers[53][x] if x else 1][powers[53][y] if y else 1]
            weight=mul[factor][powers[27][value]]
            row.append(weight)
            columns[x][c][y]=weight
            paired=add[paired][mul[weight][mul[trace[x]][trace[y]]]]
        check(row)
    for x,c in product(F,repeat=2):
        check(columns[x][c])
    assert paired==1
    print(f"m=3: {81**3} points, {2*81**2} lines, {42*81**2} zero moments, trace-product pairing={paired}.")


if __name__ == "__main__":
    transform()
    quotient()
    roots()
    lines()
