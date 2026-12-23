"""Finite tests of the clock examples and equal observations. Python 3.10+."""
def star(n):
    # The tower immediately above n descends one level under ceil(log2).
    depth=0
    while n>1:
        n=(n-1).bit_length()
        depth+=1
    return depth

def words(n,c):
    return 1 << (c*n.bit_length())

def length(C,t):
    return (C*t+star(t)-1)//star(t)

def clock(n,d,library):
    # r3 is always zero. In-memory "accept" is charged separately below.
    program=[("len",)] if library else []
    program += [("one",)]+[("mul",)]*d+[("val",4),("div",),("val",1)]
    top=len(program)
    program += [("sub",),("jz",1,top+3),("jz",3,top)]
    program += [("print",)] if library else [("accept",)]
    r=[0 if library else n,0,0,0]
    W=words(n,d)
    pc=elapsed=0
    while pc<len(program):
        ins=program[pc]
        pc+=1
        op=ins[0]
        if op=="len": r[0]=n
        elif op=="one": r[1]=1
        elif op=="mul": r[1]=(r[1]*r[0])%W
        elif op=="val": r[2]=ins[1]
        elif op=="div": r[1]//=r[2]
        elif op=="sub": r[1]=(r[1]-r[2])%W
        elif op=="jz":
            if r[ins[1]]==0: pc=ins[2]
        elif op=="print": assert r[2]==1
        elif op=="accept": return elapsed
        else: raise AssertionError(op)
        elapsed+=1
        assert elapsed<=n**d+d+6
    assert library
    return elapsed

def signatures(n,W,t,C):
    m=length(C,t)
    # At fixed n, x and u, all possible visible y prefixes are unconstrained.
    # For C=0 the complete fixed layout is identical up to t mod W.
    assert C==0 or m>=W
    mem=(t%W,min(m,W-n))
    lib=(t%W,(3+n+m)%W,min(m,max(0,W-n-2)),n+m+2<W)
    return mem,lib

def main():
    num=0
    for d,limit in ((2,96),(3,24),(4,14),(5,9)):
        for n in range(2,limit+1):
            time=3*(n**d//4)+d+3
            assert clock(n,d,False)==time and clock(n,d,True)==time+2
            assert time+2<words(n,d)
            num+=1
    print("Clock pairs checked:",num)
    n,d,c=16,2,1
    W=words(n,c)
    for t in (128,256):
        print(f"n={n}, t={t}, d={d}, c={c}, C=1, log*={star(t)}, m={length(1,t)}, W={W}, signatures={signatures(n,W,t,1)}")
    assert signatures(n,W,128,1)==signatures(n,W,256,1)
    for z in (0,1,2):
        first=clock(16,2,False)+z
        assert 128<first<=256
        print(("Memory","Memory (charged)","Library")[z], "first acceptance",first)
    trials=rare=0
    for d in range(2,13):
        for c in range(1,d):
            for n in (*range(2,401),2**16,2**32+1,2**128-1):
                W=words(n,c)
                L,N=star(n),n**d
                if star(N)>L+1 or N<=W*(3*L+2): continue
                a=W*L if star(W*L)==L else W*(L+1)
                B=N
                if star(N-W*star(N))!=star(N):
                    rare+=1
                    B=1
                    for _ in range(L):
                        B=2**B
                    assert 0<N-B<=W*(L+1)
                    assert max(0,n-2**c*(L+1))**d<=B
                p=W*star(B)
                b=(B//p)*p
                assert star(B-p)==star(b)==star(B)
                assert n<=a<=W*(L+1)<b<=B and N-W*(L+1)<=B
                assert a%(W*star(a))==b%(W*star(b))==0
                for C in (0,1,2,7,251):
                    assert signatures(n,W,a,C)==signatures(n,W,b,C)
                    assert signatures(n,W,B,C)==signatures(n,W,B-p,C)
                    for q in (W*(L+1),N-W):
                        assert signatures(n,W,q,C)[0]==signatures(n,W,q+W,C)[0]
                    trials+=1
    print("Exceptional triples (n,d,c) in this sample:",rare)
    print("Finite endpoint checks including certificate constants 0, 1, 2, 7, 251:",trials)

if __name__=="__main__":
    main()
