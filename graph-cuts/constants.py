"""Finite tests and exact rational comparisons for Tests.md and Corners.md."""
from fractions import Fraction as Q
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")


def values(n,a):
    h=n//2
    base=(h-a)**2//2
    c=Q(base)+Q(n*(n-1),8)-Q(a,2)
    return h-a,base,c


def stars():
    for n in list(range(4,82,2))+[510,1020,5610]:
        h=n//2
        for a in (0,1):
            bad=[i for i in range(n+1) if i%2!=a]
            core=[i for i in bad if 0<i<n]
            count,base,c=values(n,a)
            assert count==len(core) and c<h*h
            assert sum(n-i for i in bad)==h*(h+a)
            assert sum(max(n-2*i,0) for i in core)==base
            s=h-(h%2!=a)
            k=sum(i<s for i in core)
            assert 2*(s*(count-k)+(n-s)*k)==2*base+s*(n-s)-a
            # Compute full profiles by summing the two linear pieces separately.
            orig=[sum(n-i for i in bad)]
            for w in range(n+1):
                if w:
                    orig.append(orig[-1]+sum(1 if w<=i else -1 for i in bad) if n<100
                                else orig[-1]+len(bad)-2*((w+a)//2))
                if w==0:
                    delta=sum(min(i,n-i) for i in core)+n*a
                adj=orig[w]-delta
                assert 2*adj==2*base+w*(n-w)+(w+a)%2-a
                if n<100:
                    assert adj==sum(min(w+max(n-2*i,0),n-w+max(2*i-n,0)) for i in core)
            assert all(2*orig[w]-orig[w-1]-orig[w+1]==2*((w+a)%2)
                       for w in range(1,n))
            if n>100:
                print(f"n={n}, a={a}, auxiliaries {len(bad)} -> {count}, cost at zero {orig[0]} -> {base}, centered cost {c}")
    print("All weights, even arities 4..80 plus 510, 1020 and 5610, both right sides.")


def fourier():
    # All sign tables on the 3-dimensional binary vector space.
    X=range(8)
    character=[[1-2*((x&y).bit_count()%2) for x in X] for y in X]
    tests=0
    for f in product([-1,1],repeat=8):
        masks=[sum(f[x]*character[y][x] for x in X)**2 for y in X]
        assert sum(masks)==64
        for d in X:
            assert 8*sum(f[x]*f[x^d] for x in X)==sum(masks[y]*character[y][d] for y in X)
            tests+=1
    print(f"{tests} exact correlation identities over 256 sign tables.")


def grouped():
    # Three slots at a repeated point and one other slot. Here the field is F2
    # and each quadratic function on a one-bit alphabet is its two-bit truth table.
    tests=0
    for fs in product(range(4),repeat=4):
        grouped=(fs[0]^fs[1]^fs[2],0,0,fs[3])
        for x,y in product(range(2),repeat=2):
            residual=((fs[0]^fs[1]^fs[2])>>x ^ (fs[3]>>y))&1
            for u,v in product(range(2),repeat=2):
                for c in (0,1):
                    lhs=rhs=0
                    for f,z in zip(grouped,(x,u,v,y)):
                        t=c*f
                        a=int(t==0)
                        d=t^(3*a)
                        assert d!=0
                        lhs^=(d>>z)&1
                        rhs^=a
                    assert (lhs^rhs)==c*residual
                    tests+=1
    print(f"{tests} repeated-point evaluations including independently chosen dummy values.")


def bounds():
    # Coefficients of (1, beta0, beta1, gamma) in the three lower bounds.
    weights=[33,88,2]
    forms=[(0,1,0,0),(Q(1,4),Q(-1,4),Q(1,8),0),(0,Q(-11,2),Q(-11,2),Q(1,2))]
    assert [sum(w*row[i] for w,row in zip(weights,forms)) for i in range(4)]==[22,0,0,1]
    gamma=Q(1,2**52)
    alpha=Q(22,123)
    collision=Q(1,2**182)
    eta=Q(5,2**91)
    B=Q(121*comb(510,2)+2*comb(5610,2),4*123)
    assert B<96000
    D=gamma/246-collision/2-2*eta*B
    for a in (0,1):
        c=(33*values(510,1)[2]+88*values(510,0)[2]+2*values(5610,a)[2])/123
        U=c+alpha/2+eta*B
        V=U+D
        assert 0<U<V<192000
        assert D>U/2**78 and 5610**2-1>V
        F=800000
        S=F+V
        assert 2*F>Q(4,3)*S and S>9*B and S<992000
        assert S>(F+U)*(1+Q(1,2**80))*(1+Q(1,2**96))
        assert 9*(2**110-1)>16*S and 9*2**110>16*S
    assert (1+Q(2806,2**110))**2 < 1+Q(1,2**96)
    assert 2**182>=comb(22,2) and Q(comb(22,2),2*(2**182)**4)<collision
    print("Soundness coefficients (1, beta0, beta1, gamma) = (22, 0, 0, 1) before division by 123.")
    print("Mean pair coefficient =",B,"< 96000. Honest threshold < 192000.")
    print("Minimum Bisection: gap above 2^-78. Uniform Sparsest Cut: gap above 2^-80.")


if __name__=="__main__":
    stars()
    fourier()
    grouped()
    bounds()
