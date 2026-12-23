"""An independent arithmetic test for Endpoints.md. Python 3.10+, no imports beyond stdlib."""
from functools import lru_cache
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions")


def divup(a,b):
    return (a+b-1)//b


def folded():
    total=excluded=0
    for L in range(5,61):
        ell=L+1
        W=1<<(8*ell*ell).bit_length()
        for phase in range(ell):
            # T is an artificial break, with every possible residue of T/W.
            T=W*(3*ell+phase)
            def view(t):
                return (t%W,divup(t,L if t<=T else ell)%W)
            count=0
            for h in range(1,ell):
                total+=1
                N=T+h*W+h*h
                target=view(N)
                assert target[0]==h*h
                # Enumerate all late times with matching time residue.
                assert all(view(N-i*W)!=target for i in range(1,h+1))
                # Search every early time having the required residue and m >= W.
                # The last time below L*W with this residue is included for
                # completeness. Still earlier times cannot have m >= W.
                matches=[k*W+h*h for k in range(L-1,T//W)
                         if divup(k*W+h*h,L)>=W and view(k*W+h*h)==target]
                arithmetic=(L*target[1]-N)%W < L
                edge=(phase+h)%ell==0 and h*h<=L*divup(h*h,ell)
                assert bool(matches)==arithmetic==edge
                if matches:
                    assert min(matches)<=W*ell
                    count+=1
                    excluded+=1
            assert count<=1
    print("Synthetic log-star changes, L=5..60, all phases.")
    print(f"{total} endpoints, {excluded} earlier collisions, never more than one per phase.")


@lru_cache(None)
def phi(m):
    return sum(gcd(i,m)==1 for i in range(1,m+1))


def power(m,exponent):
    # exponent is known to be >= v2(m), but supplied only modulo phi(m).
    return pow(2,phi(m)+exponent%phi(m),m)


@lru_cache(None)
def tower(i,m):
    if m==1:
        return 0
    if i<=4:
        return (1,2,4,16,65536)[i]%m
    return power(m,tower(i-1,phi(m)))


def phase_at(L):
    # p/2 = 2^(2^(T_(L-2)-1) - 1)
    ell=L+1
    t=phi(ell)
    j=power(t,tower(L-2,phi(t))-1)
    return power(ell,j-1)


def actual():
    retained=lost=0
    first=[]
    for L in range(5,257):
        phase=phase_at(L)
        if L<=6:
            top=16 if L==5 else 65536
            assert phase==pow(2,(1<<(top-1))-1,L+1)
        g=(-phase)%(L+1)
        misses=int(g!=0 and g*g<=L*divup(g*g,L+1))
        if misses and len(first)<8:
            first.append((L,g))
        retained+=L-misses
        lost+=misses
    print("Actual tower residues, L=5..256, by modular exponentiation.")
    print(f"Admissible endpoints {retained}, excluded {lost}. First excluded (L,h): {first}")


if __name__=="__main__":
    folded()
    actual()
