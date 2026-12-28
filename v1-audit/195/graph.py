"""Run with Python 3.10+ and assertions enabled. Build one full matrix and traverse two graphs implicitly."""
from fractions import Fraction
from itertools import product

def field_product(x,y):
    out=0
    while y:
        if y&1:
            out^=x
        y >>= 1
        x <<= 1
        if x&64:
            x ^= 0b1000011
    return out

def coordinates():
    # Basis 1,x,...,x^5 of the field with x^6=x+1.
    result=[]
    for t in range(64):
        powers=[1]
        for _ in range(16):
            powers.append(field_product(powers[-1],t))
        if t:
            assert len({field_product(t,i) for i in range(64)}) == 64
        encoded=[0]*6
        for k,v in product(range(17),range(6)):
            value=field_product(powers[k],1<<v)
            for u in range(6):
                encoded[u] |= ((value>>u)&1) << (6*k+v)
        result.append(encoded)
    return result

def base_graph():
    # At N_2=H all shifts are trivial. Each bit is an actual unknown vertex.
    powers=coordinates()
    nx=64*17*6
    n=2*nx
    parent=list(range(n))
    def root(j):
        while j != parent[j]:
            parent[j]=parent[parent[j]]
            j=parent[j]
        return j
    basis={}
    edges=0
    num=0
    for a,b,i in product(range(64), range(64), range(6)):
        row=(powers[a][i] << (102*b)) | (powers[b][i] << (nx+102*a))
        edges+=row.bit_count()
        num+=1
        # Connected components using one incident column as the anchor of each row.
        vertex=root(102*b+i)
        z=row
        while z:
            j=z.bit_length()-1
            parent[root(j)]=vertex
            z ^= 1<<j
        # Incremental elimination in the rectangular system over F_2.
        while row:
            k=row.bit_length()-1
            if k not in basis:
                basis[k]=row
                break
            row^=basis[k]
    assert len({root(j) for j in range(n)}) == 1
    assert n-len(basis)==6*17**2
    assert num+n==37632
    print("one sheet:",num,"equations,",n,"unknowns,",edges,"edges, connected")
    print("rectangular rank",len(basis),"adjacency rank",2*len(basis),
          "normalized",Fraction(2*len(basis),num+n))

def first_balls():
    # H/N_3 is additive GF(64) in the scalar coefficient of z^2.
    # The shift on an X edge at (a,b) is a^8 b. In H/N_2 it is zero.
    table=coordinates()
    def bits(value):
        while value:
            k=value.bit_length()-1
            yield k
            value^=1<<k
    rows=[[list(bits(mask)) for mask in line] for line in table]
    cols=[[] for _ in range(102)]
    for t,i in product(range(64),range(6)):
        for k in rows[t][i]:
            cols[k].append((t,i))
    shift=[]
    for a in range(64):
        v=a
        for _ in range(3):
            v=field_product(v,v)
        shift.append([field_product(v,b) for b in range(64)])
    assert set(shift[1])==set(range(64))
    off=64*64*6
    def neighbors(v,mask):
        g,j=divmod(v,37632)
        if j<off:
            z,i=divmod(j,6)
            a,b=divmod(z,64)
            x=(g^(shift[a][b]&mask))*37632+off+102*b
            y=g*37632+off+102*(64+a)
            for k in rows[a][i]:
                yield x+k
            for k in rows[b][i]:
                yield y+k
        else:
            line,k=divmod(j-off,102)
            if line<64:
                b=line
                for a,i in cols[k]:
                    yield (g^(shift[a][b]&mask))*37632+6*(64*a+b)+i
            else:
                a=line-64
                for b,i in cols[k]:
                    yield g*37632+6*(64*a+b)+i
    histories=[]
    for D in (1,64):
        # Root equation a=b=0 and first basis coordinate.
        visited=bytearray(37632*D)
        visited[0]=1
        layer=[0]
        history=[1]
        for r in range(1,5):
            new=[]
            for v in layer:
                for w in neighbors(v,D-1):
                    if not visited[w]:
                        visited[w]=1
                        new.append(w)
            layer=new
            history.append(history[-1]+len(layer))
        histories.append(history)
        print("sheets",D,"full rooted ball sizes for r=0..4",*history)
    x,y=histories
    assert x[:4]==y[:4] and y[4]-x[4]==63**2

def mul(a,b):
    # Ordinary polynomials over the binary field, bit i is coefficient i.
    ans=0
    while b:
        low=b&-b
        ans^=a<<(low.bit_length()-1)
        b^=low
    return ans

def square_matrix(P):
    a,b,c,d=P
    return (mul(a,a)^mul(b,c),mul(b,a^d),mul(c,a^d),mul(d,d)^mul(b,c))

def power_witness():
    # P at unit increments has rows (1+z^2,z) and (z,1).
    P=(5,2,2,1)
    for k in range(1,21):
        P=square_matrix(P)
        m=1<<k
        a,b,c,d=P
        assert mul(a,d)^mul(b,c)==1
        assert a^d==1<<(2*m)
        assert all((u & ((1<<m)-1))==0 for u in (a^1,b,c,d^1))
        assert ((a^1)>>m)&1 and ((d^1)>>m)&1
        if k in (1,2,12,17,20):
            print("m",m,"first matrix change",m,"trace degree",2*m,
                  "predicted first discrepant radius",2*m)
        if k>=17:
            assert Fraction(m,2048)>=64
            assert Fraction(2,6272)*(1-Fraction(2048,m))>=Fraction(1,6272)
    print("verified 20 exact matrix powers, with no reduction modulo z^m")

def folded_cycles():
    # The degree-zero equations and unknowns on the four unit-grid crossings
    # form an 8-cycle at one sheet. Winding m/2 times closes it at N_m.
    for k in range(1,11):
        m=1<<k
        short=4*m
        long=8*m
        for r in range(2*m+1):
            def ball(size):
                return {j%size for j in range(-r,r+1)}
            assert (len(ball(short))==len(ball(long))) == (r<2*m)
    print("unit-grid cycles alone: first unequal radius 2m for m=2,4,...,1024")

if __name__=="__main__":
    assert __debug__
    base_graph()
    first_balls()
    power_witness()
    folded_cycles()
