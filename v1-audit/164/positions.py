"""Finite check of the tape positions at the middle read of the 15-instruction example."""
from itertools import product

def tape(x,n):
    d=len(x)
    if d==n:
        return [n+int(x[:n//2]==x[n//2:])]
    return tape(x+(0,),n)+[d]+tape(x+(1,),n)

def until_read(r, n, state):
    pc, regs, cursor=state
    b=list(regs)
    mask=(1<<(n+1).bit_length())-1
    while pc not in (4,14):
        if pc==0: b[0]=n
        elif pc==1: b[1]=1
        elif pc==2: b[3]=(b[0]-b[2])&mask
        elif pc in (3,5,8,9,11):
            a,t={3:(3,12),5:(4,10),8:(5,10),9:(6,6),11:(6,2)}[pc]
            if b[a]==0:
                pc=t
                continue
        elif pc in (6,12):
            b[5]=r[cursor]
            cursor+=1
        elif pc==7: b[5]=(b[5]-b[2])&mask
        elif pc==10: b[2]=(b[2]+b[1])&mask
        elif pc==13: b[5]=(b[5]-b[0])&mask
        else: raise AssertionError(pc)
        pc+=1
    return pc,tuple(b),cursor

def feed(r,n,state,bits):
    for u in bits:
        pc,regs,cursor=state
        assert pc==4
        state=until_read(r,n,(5,regs[:4]+(u,)+regs[5:],cursor))
    return state

if not __debug__:
    raise RuntimeError("run without -O")
for m in range(1,7):
    n=2*m
    r=tape((),n)
    start=until_read(r,n,(0,(0,)*7,0))
    words=list(product((0,1),repeat=m))
    work=set()
    rows=set()
    for i,x in enumerate(words):
        state=feed(r,n,start,x)
        assert state[0]==4 and state[2]==i*(2**(m+1))
        assert state[1]==(2*m,1,m,m,i%2,0,0)
        work.add(state[:2])
        row=[]
        for j,y in enumerate(words):
            pc,regs,cursor=feed(r,n,state,y)
            assert pc==14 and regs[5]==int(i==j)
            assert cursor==2*((i<<m)+j)+1
            row.append(regs[5])
        rows.add(tuple(row))
    assert len(work)==2 and len(rows)==2**m
    print(n,'bits,',len(work),'work states,',len(rows),'distinct continuations,',len(words)**2,'inputs')
