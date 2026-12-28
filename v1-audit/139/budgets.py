"""Exact integer checks of the two translations. Large sizes are powers of two."""
from itertools import product

def rules(k, w, K, s, rho, A):
    # One lost site bit and a power-of-two local size s.
    assert s == 1 << (s.bit_length()-1)
    sig = s.bit_length()-1+k
    paper = A*(rho+w*4**k+1) <= s and A*s*2**k <= 2**w
    lean = A*(2**K+w*4**k) <= 2**sig and sig+A <= w
    return paper,lean

assert rules(6,32,28,2**20,1,2)==(True,False)
assert rules(6,32,7,2**13,1,2)==(False,True)
print('one-round tests: paper only, Lean only')

def log_up(x):
    assert x>=1
    return (x-1).bit_length()

def sum_le(terms, cap):
    # Each term has the form a * 2**b. Shift by the largest binary
    # exponent in the list. When the caps are huge the following
    # sufficient condition avoids building the integers themselves.
    return max(log_up(a)+b for a,b in terms)+log_up(len(terms))<=cap

def forward(t,a,A):
    n = 2**t
    R = 3*t+2
    r = a*R
    assert r<=n and R*log_up(2*A)<n and 19*n>=log_up(30*n)
    # Copy budget in front of the first step.
    assert sum_le([(4,19*n),(2,0)],20*n+3*t+1) and 3*t+2==R
    for j in range(R):
        s = 20*n+R+(a-1)*j
        rho = 19*n+j*log_up(2*A)
        k = 3*n+a*(R-j-1)
        assert sum_le([(A,rho),(A*30*n,2*k),(A,0)],s)
        assert log_up(A)+s+k<=30*n
        assert rho>=log_up(30*n)
    assert 20*n+R+(a-1)*R+3*n==23*n+r
    return R

def reverse(t,a,C,b):
    n = 2**t
    R = b*t+2
    r = a*R
    assert r<=n and R*log_up(C+1)<n
    K = 7*n+r
    sig = 39*n+r-2
    assert sig + R == 32*n+b*t+K
    if C:
        assert sum_le([(C,K+28*n),(C*64*n,2*K)],sig)
    assert sig+R+C <=64*n
    local = sig-7*n
    assert 28*n+r<=32*n
    # 2s + 4u + 2 <= 4s, checked as 4u + 2 <= 2s.
    assert sum_le([(4,28*n+r),(2,0)],local+1)
    assert local+2==32*n+r
    return R

cases_f=cases_r=rounds_f=rounds_r=0
for t,a,C in product(range(15,24),[0,1,2,3,5,13,31,64],[0,1,2,3,17,127,2048]):
    if a and C:
        rounds_f+=forward(t,a,C)
        cases_f+=1
    for b in (1,2,3,9,20):
        rounds_r+=reverse(t,a,C,b)
        cases_r+=1
print('formal universal sum with paper rule:',cases_f,'cases,',rounds_f,'rounds')
print('paper universal sum with formal rule:',cases_r,'cases,',rounds_r,'rounds')

# Every embedding of one site bit into two position bits. Use two
# independent rows, enumerate the copies and restore every input
# of the translated signed circuit.
examples=0
for step in (1,2,3):
    reps = [0,min(set(range(4))-{0,step})]
    slot = {(rep ^ (a*step)):(j,a) for j,rep in enumerate(reps) for a in range(2)}
    for x in range(256):
        def read(pos,row):return x>>(2*pos+row)&1
        def encoded(a):
            return sum(read(rep ^ (a*step),i)<<(2*j+i)
                       for j,rep in enumerate(reps) for i in range(2))
        # Check every bad copy once. Its product of checks must vanish.
        good = [c for c in product(range(16),repeat=2) if all(c[a]==encoded(a) for a in range(2))]
        assert len(good)==1
        c=good[0]
        for a,p,i in product(range(2),range(4),range(2)):
            j,h=slot[p]
            assert read(p ^ (a*step),i)==(c[a^h]>>(2*j+i)&1)
            examples+=1
print('restored translated bits',examples)
