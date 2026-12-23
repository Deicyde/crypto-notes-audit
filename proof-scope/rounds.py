"""Rational and integer checks for Rounds.md. Standard library only."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run without optimization.")

z=Q(11,2)
inv_decay=Q(22,13)
assert inv_decay**7 > z**2
assert Q(112+16,256)+1/z<1


def floor_log(x):
    assert x>=1
    return (x.numerator//x.denominator).bit_length()-1


def log_interval(x):
    # Exact dyadic bounds on log2(x), including rational non-integers.
    bits=1<<17
    q=floor_log(x**bits)
    return Q(q,bits),Q(q+1,bits)


def parameters(m):
    size=z**m
    h=floor_log(size)
    N=next(i for i in range(1,7*m+1) if inv_decay**i>=size**2)
    u=256*m**3*size  # reciprocal of rho
    E=floor_log(4*u)+1  # strictly above ln(4/rho)
    assert inv_decay**(N-1)<size**2<=inv_decay**N
    assert 2**h<=size<2**(h+1) and N<=7*m
    marked=2*m*N*(N+1)/u
    high=size/z/inv_decay**N
    bottom=2*(N+1)/u
    assert marked*size<=Q(112,256) and high*size<=1/z and bottom*size<=Q(16,256)
    assert (marked+high+bottom)*size<1
    # C = 4P+4 <= 8P. Thus C^m < bound * d.
    bound=(2048*m*N*E*u**3)**m*(2*E*u)
    return h,N,floor_log(bound)+1


def main():
    a,b=log_interval(z)
    c,d=log_interval(inv_decay)
    assert Q(14315,1000)**2<48*a/(d*d) and 48*b/(c*c)<Q(14316,1000)**2
    print('4 sqrt(3 log2(11/2)) / log2(22/13) is strictly between 14.315 and 14.316.')
    candidates={m:parameters(m) for m in range(1,65)}
    print('Verified contraction, marked-set and support inequalities for m=1..64.')
    L=4000
    costs={-1:0}
    schedule={}
    # From t to t-h bits, until the symbol count drops below one.
    # Each term is rounded up. This yields a witness, no optimality claim.
    for t in range(L+2):
        choices=[]
        for m,(h,N,B) in candidates.items():
            rank_bits=min(t,L)
            local=N*((B+rank_bits+m-1)//m)
            choices.append((local+costs[max(-1,t-h)],m))
        costs[t],schedule[t]=min(choices)
    t=L+1
    result=costs[t]
    seq=[]
    verify=0
    while t>=0:
        m=schedule[t]
        h,N,B=candidates[m]
        seq.append(m)
        verify+=N*((B+min(t,L)+m-1)//m)
        t-=h
    assert verify==result==3422225 and result<L*856
    print('L=4000 level counts in order:',','.join(map(str,seq)))
    print('Sum of integer base-two cost exponents:',result)
    print('Upper exponent on d:',(result+L-1)//L)


if __name__=='__main__':
    main()
