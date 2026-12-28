"""Finite controls for note 167. Only Python's standard library is required."""
from itertools import product

def length(p,s,d):
    return (2*s+3+2*d+
            p*(p+7+s*(7+s))+(p-1)*(p+8+s*s*(12+2*s)))

def bit_count(p,s,d):
    # Count directly from the nested truth tables, with d true values.
    # Each finite map has a terminal bit and two bits per key-value pair
    # in addition to the key and the value. Unary i has length 2*i+1.
    unary=lambda i:2*i+1
    out=1+unary(s)+1
    for arity,labels in ((1,p),(2,p-1)):
        for label in range(labels):
            out+=2+1+unary(arity)+unary(label)+1
            for arg in product(range(s),repeat=arity):
                out+=2+1+sum(2+unary(i)+unary(x) for i,x in enumerate(arg))+1
    return out+2*d

def counts():
    lengths=pairs=0
    for s in range(257):
        m=(s+1)**2//4
        assert m==max(q*(s-q+1) for q in range(s+1))
        for p in range(2,7):
            assert length(p,s,m)<length(p,s+1,0)
            if s<=10:
                for d in range(m+1):
                    assert length(p,s,d)==bit_count(p,s,d)
                    lengths+=1
        if s<8:
            continue
        for d in range(m+1):
            q=min((d+1)//2,(s+1)//2)
            u=s-q
            j=d-q
            assert 0<=j<=q*u
            assert q>=min(d,s)//2 and u>=s//2 and 2*j>=d-1
            if q<(s+1)//2:
                assert 2*j<=q*u
            else:
                assert q*u-j==m-d
            pairs+=1
    print(lengths,'nested table lengths matched. Consecutive size bands disjoint through 256 atoms.')
    print(pairs,'choices of size and true count checked, including both endpoints.')

def images(matrix,p):
    """All RHS vectors attained by the matrix with no restriction on inputs."""
    return {tuple(sum(a*b for a,b in zip(row,x))%p for row in matrix)
            for x in product(range(p),repeat=len(matrix[0]))}

def dense():
    n=0
    for p in range(2,7):
        for mask in product((0,1),repeat=4):
            for r1,r2,c1,c2 in product((1,-1),repeat=4):
                # Undo the signs on the grid block by row and column scalings.
                old=[[mask[0]*r1*c1,mask[1]*r1*c2],[mask[2]*r2*c1,mask[3]*r2*c2]]
                rhs={(r1*a%p,r2*b%p) for a,b in images(old,p)}
                for hole in (0,1):
                    matrix=[[1+mask[0],1+mask[1],1,1],
                            [1+mask[2],1+mask[3],1,1],
                            [1,1,1-hole,1],
                            [1,1,1,1]]
                    key=(p,mask,hole)
                    if key not in cache:
                        cache[key]={(a,b) for a,b,c,d in images(matrix,p) if c==d==0}
                    assert rhs==cache[key]
                    assert sum(x%p==0 for row in matrix for x in row)==hole+(sum(mask) if p==2 else 0)
                    n+=1
    print(n,'signed block and padding cases matched every attainable right-hand side.')

def grids():
    n=0
    for p in range(2,7):
        for m in (1,2,3,8,16,100):
            a=0
            e=0
            for i,choose in enumerate([1,3,3,1]):
                rows=choose*2**(3-i)*(m-1)**i*p**(6+3*i+i*(i-1)//2)
                a+=rows
                e+=(3+i)*rows
            b=3*m*p**3*(2+(m-1)*p)**2
            h=8*32*p**18*m**3
            assert 8*(a+b)<=h and e<=h
            for q,u in [(h,h),(h,2*h+1),(3*h+1,h)]:
                cells=q*u
                holes=e if p==2 else 0
                for j in (h,cells//2,cells//2+1,cells-h,cells-holes):
                    fill=j-e if 2*j<=cells else cells-j-holes
                    assert 0<=fill<=(q-a-1)*(u-b-1)
                    n+=1
    print(n,'exact grid counts fit, including the transition between sparse and dense padding.')

cache={}
if __name__=='__main__':
    counts()
    dense()
    grids()
