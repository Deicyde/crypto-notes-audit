"""A concrete program pair for the exceptional lengths. Python 3.10+.
Only the counted three-instruction delay loop is evaluated in closed form.
The verifier never inspects data or certificates. Its inputs are virtual.
"""
from collections import defaultdict

def special(source):
    # Register Z stays zero. Jump J is a jump on zero, unconditional on Z.
    a=[("len","n")] if source else [("in","n","Z")]
    a += [
        ("const","one",1), ("const","two",2), ("const","three",3), ("const","cap",16),
        ("div","a","n","cap"), ("J","a","no"),
        ("sub","p","n","one"), ("sub","a","p","one"), ("and","a","p","a"),
        ("J","a","power"), ("J","Z","no"),
        ("power",), ("add","q","p","Z"),
        ("bits",), ("shr","q","q","one"), ("J","q","found"),
        ("add","j","j","one"), ("J","Z","bits"),
        ("found",), ("mul","goal","j","two"), ("add","r","one","Z"),
        ("tower",), ("xor","a","r","goal"), ("J","a","match"),
        ("div","a","goal","r"), ("J","a","no"),
        ("shl","r","one","r"), ("J","r","no"),
        ("add","h","h","one"), ("J","Z","tower"),
        ("match",), ("add","L","h","one"), ("add","ell","L","one"),
        ("div","a","ell","three"), ("mul","b","a","three"), ("xor","b","b","ell"),
        ("J","b","divisible"), ("J","Z","no"),
        ("divisible",), ("div","b","a","two"), ("J","b","no"),
        ("sub","b","a","one"), ("and","b","a","b"), ("J","b","special"), ("J","Z","no"),
        ("special",)]
    return a

def compile_program(source):
    if source:
        code=[("const","tick",3),("const","clock",2)]
        core=special(True)+[("mul","target","p","p"),("add","target","target","one")]
        for i in core:
            if len(i)>1:
                code += [("add","clock","clock","tick"),("add","Z","Z","Z")]
            code.append(i)
        code += [("sub","q","target","clock"), ("sub","q","q","tick"), ("div","q","q","tick"),
                 ("delay",), ("sub","q","q","one"), ("J","q","yes"), ("J","Z","delay")]
    else:
        code=special(False)+[("len","m"),("sub","m","m","n"),("sub","m","m","three"),
                             ("in","t","one"),("mul","a","L","m"),("sub","a","a","t"),
                             ("div","a","a","L"),("J","a","no"),("J","Z","yes")]
    # Rejection prints zero then jumps past the print-one instruction.
    code += [("no",),("print","Z"),("J","Z","end"),("yes",),("print","one"),("end",)]
    labels,prog={},[]
    for i in code:
        if len(i)==1:
            labels[i[0]]=len(prog)
        else:
            prog.append(i)
    return prog,labels

src=compile_program(True)
ver=compile_program(False)

def run(n,t=None,m=None):
    source=t is None
    prog,labels=src if source else ver
    width=n.bit_length()*(2 if source else 1)
    mask=(1<<width)-1
    r=defaultdict(int)
    pc=count=0
    out=[]
    accelerated=None
    while pc<len(prog):
        if pc==labels.get("delay"):
            assert prog[pc:pc+3]==[("sub","q","q","one"),("J","q","yes"),("J","Z","delay")]
            assert count==r["clock"]+3 and r["q"]>0 and r["one"]==1 and r["Z"]==0
            assert count+3*r["q"]==r["target"]
            accelerated=count
            count+=3*r["q"]-1
            r["q"]=0
            pc=labels["yes"]
        op,d,*b=prog[pc]
        count+=1
        pc+=1
        if op=="J":
            if not r[d]: pc=labels[b[0]]
            continue
        if op=="print":
            out.append(r[d])
            continue
        if op=="in":
            assert not source
            z=(n,t)[r[b[0]]]
        elif op=="len": z=n if source else n+m+3
        elif op=="const": z=b[0]
        else:
            x,y=(r[v] for v in b)
            if op=="add": z=x+y
            elif op=="sub": z=x-y
            elif op=="mul": z=x*y
            elif op=="div": z=x//y if y else 0
            elif op=="and": z=x&y
            elif op=="xor": z=x^y
            elif op=="shr": z=x>>y if y<width else 0
            elif op=="shl": z=x<<y if y<width else 0
            else: raise AssertionError(op)
        r[d]=z&mask
    assert len(out)==1
    return out[0],count,accelerated

def main():
    for n in range(2,4097):
        assert run(n)[0]==run(n,n,1)[0]==0
    print("All n from 2 to 4096 rejected by the selector in both programs.")
    j=32768
    n=2**j+1
    W=2**(j+1)
    T=(n-1)**2
    N=n*n
    bit,charge,setup=run(n)
    assert bit==1 and charge==T+1
    print("j=32768, L=5, c=1, d=2. Source steps before the delay loop:",setup)
    print("Source first acceptance = 2^65536 + 1 (only the delay loop was accelerated).")
    tests=0
    for t in (n,n+1,T-W-1,T-W,T-W+1,T-1,T,T+1,T+2,T+W//2,T+W-1,T+W,N):
        l=5 if t<=T else 6
        m=(t+l-1)//l
        bit,cost,_=run(n,t,m)
        assert bit==(t>T) and cost<=m
        tests+=1
        if t in (T-W+1,T+1):
            print("Late" if t>T else "Early","deadline, t mod W =",t%W,
                  "floor(12 * (m mod W)/W) =",12*(m%W)//W,"answer =",bit,"cost =",cost)
    print("Exact verifier runs including both endpoints:",tests)
    # For t=T+v over the entire upper interval, m mod W stays between these bounds.
    lo=(T+1+5)//6
    hi=(N+5)//6
    assert lo//W==hi//W and 3*(lo%W)>=W and 6*(hi%W)<=5*W+12
    assert W-hi%W>=5 and lo%W>5
    print("The residue bounds hold for all W+1 late deadlines at this size.")

if __name__=="__main__":
    main()
