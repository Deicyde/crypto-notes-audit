"""Two concrete separate-array RAM programs for Endpoints.md (Python 3.10+).
One instruction per tuple except label declarations. The long delay loop alone
is counted in closed form. Arrays, certificates and test names are virtual.
"""
from collections import defaultdict
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def prefix(source):
    first = ("length","n") if source else ("input","n","zero")
    return [
        first, ("const","one",1), ("const","two",2), ("const","three",3),
        ("const","cap",16), ("div","x","n","cap"), ("jz","x","no"),
        ("add","v","n","zero"), ("bits",), ("shr","v","v","one"),
        ("jz","v","found"), ("add","j","j","one"), ("jz","zero","bits"),
        ("found",), ("shl","p","one","j"), ("sub","h","n","p"),
        ("jz","h","no"), ("mul","goal","two","j"), ("add","b","one","zero"),
        ("tower",), ("xor","x","b","goal"), ("jz","x","match"),
        ("less","x","b","goal"), ("jz","x","no"),
        ("shl","b","one","b"), ("jz","b","no"),
        ("add","a","a","one"), ("jz","zero","tower"),
        ("match",), ("add","L","a","one"), ("const","five",5),
        ("less","x","L","five"), ("jz","x","big"), ("jz","zero","no"),
        ("big",), ("add","ell","L","one"), ("less","x","h","ell"),
        ("jz","x","no"), ("div","v","p","two"), ("add","v","v","h"),
        ("mod","r","v","ell"), ("div","q","p","ell"),
        ("mod","d","p","ell"), ("mul","rr","r","two"),
        ("mul","M","rr","q"), ("mul","v","rr","d"),
        ("mul","z","h","h"), ("add","v","v","z"),
        ("add","v","v","L"), ("div","v","v","ell"),
        ("add","M","M","v"),
        # Test R >= L without forming a negative residue in double width.
        # For r != 0 the inequality is automatic; for r == 0 it is L*M < z.
        ("jz","r","edge"), ("jz","zero","keep"),
        ("edge",), ("mul","v","L","M"), ("less","x","v","z"),
        ("jz","x","no"), ("keep",)
    ]


@lru_cache(None)
def compile_ram(source):
    if source:
        # Triple all executed prefix instructions, keeping the exact elapsed count.
        code=[("const","tick",3), ("const","elapsed",2)]
        for op in prefix(True)+[("mul","target","n","n"), ("const","ten",10)]:
            if len(op)>1:
                code += [("add","elapsed","elapsed","tick"), ("add","zero","zero","zero")]
            code.append(op)
        code += [
            ("sub","v","target","elapsed"), ("sub","v","v","ten"),
            ("div","q","v","three"), ("mul","x","q","three"),
            ("sub","rem","v","x"),
            ("delay",), ("sub","q","q","one"), ("jz","q","tail"), ("jz","zero","delay"),
            ("tail",), ("jz","rem","r0"), ("sub","rem","rem","one"),
            ("jz","rem","r1"), ("jz","zero","r1"),
            ("r0",), ("jz","zero","r1"),
            ("r1",), ("add","zero","zero","zero"), ("add","zero","zero","zero"), ("jz","zero","yes")
        ]
    else:
        code=prefix(False)+[
            ("input","t","one"), ("xor","x","t","z"), ("jz","x","timeok"),
            ("jz","zero","no"), ("timeok",), ("length","m"),
            ("sub","m","m","n"), ("sub","m","m","three"),
            ("xor","x","m","M"), ("jz","x","yes")
        ]
    code += [("no",),("print","zero"),("jz","zero","end"),("yes",),("print","one"),("end",)]
    labels,ins={},[]
    for op in code:
        if len(op)>1:
            ins.append(op)
        else:
            assert op[0] not in labels
            labels[op[0]]=len(ins)
    return ins,labels


def run(n,t=None,m=None):
    source=t is None
    ins,labels=compile_ram(source)
    width=n.bit_length()*(2 if source else 1)
    mask=(1<<width)-1
    pc=steps=0
    reg=defaultdict(int)
    output=[]
    while pc<len(ins):
        if pc==labels.get("delay"):
            assert ins[pc:pc+3]==[("sub","q","q","one"),("jz","q","tail"),("jz","zero","delay")]
            assert steps==reg["elapsed"]+5 and reg["one"]==1 and reg["zero"]==0
            q=reg["q"]
            assert q>0 and 0<=reg["rem"]<3
            steps+=3*q-1
            reg["q"]=0
            pc=labels["tail"]
        op,a,*args=ins[pc]
        pc+=1
        steps+=1
        if op=="jz":
            if not reg[a]:
                pc=labels[args[0]]
            continue
        if op=="print":
            output.append(reg[a])
            continue
        if op=="const": val=args[0]
        elif op=="length": val=n if source else n+m+3
        elif op=="input":
            assert not source and reg[args[0]]<2
            val=(n,t)[reg[args[0]]]
        else:
            x,y=(reg[d] for d in args)
            if op=="add": val=x+y
            elif op=="sub": val=x-y
            elif op=="mul": val=x*y
            elif op=="shl": val=x<<y if y<width else 0
            elif op=="shr": val=x>>y if y<width else 0
            elif op=="mod": val=x%y if y else x
            elif op=="div": val=x//y if y else 0
            elif op=="xor": val=x^y
            elif op=="less": val=int(x<y)
            else: raise ValueError(op)
        reg[a]=val&mask
    assert output in ([0],[1])
    return output[0],steps,reg


def main():
    for n in range(2,4097):
        assert run(n)[0]==run(n,n,1)[0]==0
    print("Both selectors reject all lengths 2 through 4096.")
    j=32768
    p=1<<j
    W=2*p
    T=p*p
    L=5
    ell=L+1
    for h in range(1,L+2):
        n=p+h
        N=n*n
        bit,cost,reg=run(n)
        target=((N+L)//ell)%W
        R=(L*target-N)%W
        selected=h<=L and R>=L
        assert bit==selected
        if h<=L:
            assert reg["M"]==target
        if selected:
            assert cost==N
        times={n,T-1,T,T+1,N-1,N}
        times.update(t for i in range(h+1) if n<=(t:=N-i*W)<=N)
        k=0
        for t in sorted(times):
            a=L if t<=T else ell
            m=(t+a-1)//a
            ans,steps,v=run(n,t,m)
            assert ans==(selected and t==N) and steps<=m
            if selected:
                assert v["M"]==target and v["z"]==N%W
            k+=1
        print(f"L=5, h={h}, selected={bool(bit)}, exact source time n^2={cost==N}, deadlines={k}")
    # Directly exercise all three tail lengths.
    ins,labels=compile_ram(True)
    for r in range(3):
        reg=defaultdict(int,{"rem":r,"one":1})
        pc=labels["tail"]
        count=0
        while pc<len(ins):
            op,a,*args=ins[pc]
            count+=1
            pc+=1
            if op=="jz":
                if not reg[a]: pc=labels[args[0]]
            elif op=="sub": reg[a]=reg[args[0]]-reg[args[1]]
            elif op=="add": reg[a]=reg[args[0]]+reg[args[1]]
            else: assert op=="print" and reg[a]==1
        assert count==6+r,(r,count)
    print("All three delay-loop exits take 6, 7 and 8 instructions respectively.")


if __name__=="__main__":
    main()
