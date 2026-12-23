"""Check how much the Boolean function depends on the choice of power basis.
Only small finite examples. Standard Python 3.10+.
"""

def reduce_poly(x,f):
    while x.bit_length()>=f.bit_length():
        x ^= f << (x.bit_length()-f.bit_length())
    return x

def irreducible(f):
    n=f.bit_length()-1
    return all(reduce_poly(f,g) for k in range(1,n//2+1) for g in range(1<<k,2<<k))

def shifted(f):
    # Substitute X+1, keeping binary coefficients.
    p=0
    for bit in bin(f)[2:]:
        p ^= (p<<1)^int(bit)
    return p

def bit_product(f,blocks):
    a=1
    for b in blocks:
        u=0
        while b:
            if b&1: u^=a
            a<<=1
            b>>=1
        a=reduce_poly(u,f)
    return a&1

def labels(f,n):
    for k in range(n,2*n):
        blocks=[]
        for _ in range(5):
            j=min(n-1,k)
            k-=j
            blocks.append(1<<j)
        assert k==0
        yield bit_product(f,blocks)

def rebuild(bits,n):
    # bits[j] is the constant term of X^(n+j) modulo the chosen polynomial.
    assert bits[0]==1
    coeff={0:1,n:1}
    for j in range(1,n):
        coeff[n-j]=bits[j]
        for h in range(1,j):
            coeff[n-j]^=coeff[n-h] & bits[j-h]
    return sum(b<<i for i,b in coeff.items())

def main():
    for n in range(2,11):
        polys=[f for f in range(1<<n,2<<n) if irreducible(f)]
        labels_seen=set()
        for f in polys:
            bits=tuple(labels(f,n))
            assert bits not in labels_seen and rebuild(bits,n)==f
            labels_seen.add(bits)
            if n%2:
                g=shifted(f)
                x=(1<<(n-1),4,1,1,1)
                assert g in polys and bit_product(f,x)!=bit_product(g,x)
        print(f'N={n}: {len(polys)} polynomials, {len(labels_seen)} distinct answer lists'+
              (', all translated pairs disagree on the fixed input' if n%2 else ''))

if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions')
    main()
