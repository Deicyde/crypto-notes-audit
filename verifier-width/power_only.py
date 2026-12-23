"""Independent Python 3.10+ finite tests for PowerOnly.md, standard library only.

L = separate input, M = in-memory with a free terminal instruction,
P = in-memory with a charged terminal instruction. Register names stand for
fixed distinct numbers, with n0,t0,u0 assigned 0,1,2. No hidden length check.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def log_star(n):
    h = 0
    while n > 1:
        n = (n - 1).bit_length()
        h += 1
    return h


def cert_length(t, C=1):
    h = log_star(t)
    return (C*t + h - 1)//h


def selector(first):
    # The guards and matched branches use only instructions in both models.
    return [
        first, ("const","one",1), ("const","two",2), ("const","three",3),
        ("const","cap",16), ("div","a","n","cap"), ("jz","a","no"),
        ("div","q","n","three"), ("mul","a","q","three"),
        ("xor","a","a","n"), ("jz","a","triple"), ("jz","z","no"),
        ("triple",), ("mul","p","q","two"), ("sub","a","p","one"),
        ("and","a","p","a"), ("jz","a","power"), ("jz","z","no"),
        ("power",), ("add","q","p","z"),
        ("bits",), ("shr","q","q","one"), ("jz","q","found"),
        ("add","j","j","one"), ("jz","z","bits"),
        ("found",), ("mul","goal","j","two"), ("add","r","one","z"),
        ("tower",), ("xor","a","r","goal"), ("jz","a","match"),
        ("div","a","goal","r"), ("jz","a","no"),
        ("shl","r","one","r"), ("jz","r","no"),
        ("add","h","h","one"), ("jz","z","tower"),
        ("match",), ("add","level","h","one"), ("add","ell","level","one"),
        ("div","a","ell","three"), ("mul","b","a","three"),
        ("xor","b","b","ell"), ("jz","b","divisible"), ("jz","z","no"),
        ("divisible",), ("div","b","a","two"), ("jz","b","no"),
        ("sub","b","a","one"), ("and","b","a","b"),
        ("jz","b","selected"), ("jz","z","no"), ("selected",)
    ]


@lru_cache(maxsize=None)
def machine(family, kind, mode):
    assert family in ("clock","last") and kind in ("L","M","P")
    assert mode in ("source","narrow","wide")
    lib, source = kind=="L", mode=="source"
    first = (("len","n") if source else ("input","n","z")) if lib else ("add","n","n0","z")
    if family == "last":
        # Input and memory are addressed from 0.
        ix = "add" if lib and not source else "sub"
        code = [first, ("const","cap",16), ("div","a","n","cap"),
                ("jz","a","no"), ("const","one",1), (ix,"i","n","one"),
                ("input" if lib else "load","a","i"), ("and","a","a","one"),
                ("jz","a","no"), ("jz","z","yes")]
    elif source:
        code = [("const","tick",3), ("const","clock",2)]
        core = selector(first) + [("mul","H","p","p"), ("add","H","H","one")]
        for instruction in core:
            if len(instruction) > 1:
                code += [("add","clock","clock","tick"), ("add","z","z","z")]
            code.append(instruction)
        code += [("sub","q","H","clock"), ("sub","q","q","tick"),
                 ("div","q","q","tick"), ("delay",), ("sub","q","q","one"),
                 ("jz","q","yes"), ("jz","z","delay")]
    elif mode == "narrow":
        assert lib
        # Every allowed power-of-two time is 0 in this word.
        code = selector(first) + [
            ("len","m"), ("sub","m","m","n"), ("sub","m","m","three"),
            ("mul","R","level","m"), ("div","a","R","level"),
            ("jz","a","no"), ("jz","z","yes")]
    else:
        code = selector(first)+[("mul","T","p","p")]
        if lib:
            code += [("input","t","one"), ("less","a","T","t"), ("jz","a","no"),
                     ("jz","z","yes")]
        else:
            code += [("lt","T","t0","yes"), ("jz","z","no")]
    if lib:
        code += [("no",), ("print","z"), ("jz","z","end"),
                 ("yes",), ("print","one"), ("end",)]
    else:
        code += [("no",), ("reject",0), ("yes",)]
        if family == "clock" and source and kind == "M":
            code += [("add","z","z","z")]
        code += [("accept",1)]
    labels, instr = {}, []
    for op in code:
        if len(op)==1:
            assert op[0] not in labels
            labels[op[0]]=len(instr)
        else:
            instr.append(op)
    return instr,labels


def run(family, kind, mode, n, t=None, last=0, u=0):
    """Run a fixed program on virtual x = (0,...,0,last) and a zero certificate."""
    lib, source = kind=="L", mode=="source"
    assert (t is None) == source and 0<=last<n
    c = 2 if mode=="wide" or (source and family=="clock") else 1
    w = c * n.bit_length()
    W = 1 << w
    mask = W-1
    m = 0 if source else cert_length(t)
    assert 0<=u<W
    if mode=="wide":
        assert t<W and n+m+3<W

    def read(i):
        assert 0<=i<W
        if lib and not source:
            if i<2:
                return (n,t)[i]
            if i==n+m+2:
                return u
            i-=2
        if i>=n:
            if not source:
                raise AssertionError("Unexpected certificate access")
            return 0
        return last if i==n-1 else 0

    instr,labels=machine(family,kind,mode)
    reg=defaultdict(int)
    if not lib:
        reg.update(n0=n,t0=0 if source else t%W,u0=u)
    out=[]
    pc=steps=0
    while pc<len(instr):
        if pc==labels.get("delay"):
            # The only acceleration. The last iteration has no back jump.
            assert instr[pc:pc+3]==[("sub","q","q","one"),("jz","q","yes"),("jz","z","delay")]
            q=reg["q"]
            assert q>0 and reg["one"]==1 and reg["z"]==0 and steps==reg["clock"]+3
            assert steps+3*q==reg["H"]==(2*n//3)**2+1
            reg["q"]=0
            steps+=3*q-1
            pc=labels["yes"]
        op, dest, *args=instr[pc]
        if op in ("accept","reject"):
            assert not lib
            return dest,steps+int(kind=="P")
        steps+=1
        pc+=1
        if op=="print":
            assert lib
            out.append(reg[dest])
            continue
        if op=="jz":
            if reg[dest]==0:
                pc=labels[args[0]]
            continue
        if op=="lt":
            assert not lib
            if reg[dest]<reg[args[0]]:
                pc=labels[args[1]]
            continue
        if op=="const":
            z=args[0]
        elif op=="len":
            assert lib
            z=n if source else n+m+3
        elif op in ("input","load"):
            assert lib == (op=="input")
            z=read(reg[args[0]])
        else:
            x,y=(reg[i] for i in args)
            if op=="add": z=x+y
            elif op=="sub": z=x-y
            elif op=="mul": z=x*y
            elif op=="div": z=x//y if y else 0
            elif op=="xor": z=x^y
            elif op=="and": z=x&y
            elif op=="shl": z=x<<y if y<w else 0
            elif op=="shr": z=x>>y if y<w else 0
            elif op=="less":
                assert lib
                z=int(x<y)
            else:
                raise ValueError(op)
        reg[dest]=z & mask
    assert lib and len(out)==1 and out[0] in (0,1)
    return out[0],steps


def observations(kind,n,t,C):
    """At fixed x, the visible certificate prefix is arbitrary up to this size."""
    W=1<<n.bit_length()
    m=cert_length(t,C)
    if kind=="L":
        return (t%W,(n+m+3)%W,min(m,max(W-n-2,0)),n+m+2 if n+m+2<W else -1)
    return (t%W,min(m,W-n))


def clock():
    for n in range(2,4097):
        for kind in "LMP":
            assert run("clock",kind,"source",n)[0]==0
            assert run("clock",kind,"wide",n,n)[0]==0
        assert run("clock","L","narrow",n,n)[0]==0
    print("Clock selectors reject all lengths from 2 through 4096 in all 7 variants.")
    j=32768
    n=3<<(j-1)
    W=1<<(j+1)
    T=1<<(2*j)
    L=log_star(n)
    assert n.bit_length()==j+1 and L==5 and W==1<<n.bit_length()
    assert 4*n*n==9*T and log_star(T)==L and log_star(n*n)==L+1
    for kind in "LMP":
        assert run("clock",kind,"source",n)==(1,T+1)
    print("j=32768, lambda=32769, L=5, W=2^32769. All three source thresholds equal 2^65536+1.")
    first=last=0
    mask=W-1
    for p in range(j+1,2*j+2):
        t=1<<p
        assert n<=t<=n*n and (t & mask)==0
        m=cert_length(t)
        residue=(L*(((n+m+3)&mask)-n-3))&mask
        assert (residue>=L)==(t>T)
        if t>T:
            last+=1
        else:
            first+=1
    print(f"Every legal power-of-two deadline checked by exact residues, {first} early and {last} late.")
    a=W*L
    b=W*(L+1)*(T//(W*(L+1))+1)
    assert n<=a<=T<b<=n*n
    for C in (0,1,2,3,7,101):
        assert observations("M",n,T,C)==observations("M",n,2*T,C)
        for kind in "LM":
            assert observations(kind,n,a,C)==observations(kind,n,b,C)
    print("Memory collision at T and 2T, both interfaces collide at a,b for C=0,1,2,3,7,101.")
    for t in (T,2*T):
        bit,cost=run("clock","L","narrow",n,t)
        assert bit==(t>T) and cost<=cert_length(t)
        print(f"Narrow library, t/T={t//T}, t mod W=0, answer={bit}, cost={cost}")
    for t in (n,a,T,T+1,b,2*T,n*n):
        for kind in "LMP":
            bit,cost=run("clock",kind,"wide",n,t)
            assert bit==(t>T) and cost<=cert_length(t)
    print("Wide verifiers agree at seven integer deadlines for each of the three conventions.")


def last_word():
    runs=0
    for n in range(2,65):
        for last in range(n):
            want=n>=16 and last%2==1
            for kind in "LMP":
                answer,cost=run("last",kind,"source",n,last=last)
                assert answer==want and (not want or cost<=n)
                for t in (n,n*n):
                    modes=("wide",) if kind=="L" else ("narrow","wide")
                    for mode in modes:
                        verdict,steps=run("last",kind,mode,n,t,last)
                        assert verdict==want and steps<=12
                        runs+=1
    n,t=31,32
    W=1<<n.bit_length()
    m=cert_length(t)
    assert W==n+1 and m==8
    # Every visible position lies strictly before the last entry of x.
    # Simulate a verifier restricted to the visible array, with arbitrary
    # nonzero certificate and test values in the invisible suffix.
    for C in (0,1,3):
        for yword,u in product((0,1,W-1), repeat=2):
            def trace(last):
                data=[n,t]+[0]*(n-1)+[last]+[yword]*cert_length(t,C)+[u]
                return tuple(v%W for v in data[:W]),len(data)%W
            assert trace(0)==trace(1)
    print(f"Last-word witnesses, {runs} verifier checks over all lengths 2..64 and all last entries.")
    print("n=31, t=32, W=32. The differing last word is at index 32 and both library views agree.")


if __name__=="__main__":
    clock()
    last_word()
