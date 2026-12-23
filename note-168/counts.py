"""Rational inequalities for a rigorous upper bound, plus independent prefix counting."""
from fractions import Fraction as Q
from itertools import combinations
from math import factorial

def compositions(s):
    for r in range(s):
        for cuts in combinations(range(1,s),r):
            yield tuple(b-a for a,b in zip((0,)+cuts,cuts+(s,)))

def check():
    # Markov with (9/8)^X and the lower bound on ln(9/8).
    assert Q(1,8)-Q(1,128)==Q(15,128)
    gap=Q(15,128)/3-Q(8,27)/8
    assert gap==Q(7,3456)>Q(1,512)
    assert Q(8,27)<=Q(16,36)
    for s in range(1,15):
        names=set()
        for a in compositions(s):
            assert sum(a)==s
            for b in (a,a+(1,),a+(2,)):
                assert b not in names
                names.add(b)
        assert len(names)==3*2**(s-1)
    print('Disjoint trial names verified for s=1..14. Special-block tail exponent >= 7/3456 > 1/512.')
    # Exact upper bound on the failure probability of one trial.
    P,h,n=16,2873,2**22
    k,b=4*P,h*P
    assert Q(h,512)>Q(28,5)
    lower=sum(Q(28,5)**i/factorial(i) for i in range(10))
    assert lower>250
    assert h//32>=12 and h//8>=12 and P*h//12>=12+(18*k).bit_length()
    delta=Q(15,250)+3*Q(1,2**12)
    assert delta<Q(1,16)
    trials=2**(P//2-1)
    assert trials==128 and 4*trials==512 and delta**trials<Q(1,2**512)
    print(f'One-trial failure < {delta} < 1/16. Trials={trials}, combined failure < 2^-512.')
    print(f'At n={n}: disjoint faces per success >= 2^{n-(P//2+18)*b}, root success >= 2^{n-18*b}.')
    assert n-(P//2+18)*b==2999136
    for L in range(1,33):
        P=16**L
        k=4*P
        assert 8*(k-P//2-2)>=27*P
        assert 6*P+3*k==18*P
        assert 2**(4*L-1)==P//2
    print('Schedule identities checked at 32 levels.')

if __name__=='__main__':check()
