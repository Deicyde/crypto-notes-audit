"""Finite checks for the switched covers. Standard library, Python 3.10+."""
from collections import Counter, deque
from itertools import product


def moves(d, n):
    states = list(product(range(d), range(2), range(n)))
    number = {x:i for i,x in enumerate(states)}
    shift = tuple(number[(i+1)%d, j, (t+int(i==d-1 and j==0))%n] for i,j,t in states)
    flip = tuple(number[i, j^int(i==1), t] for i,j,t in states)
    assert sorted(shift) == sorted(flip) == list(range(2*d*n))
    if n > 1:
        small = moves_without_test(d,n//2)
        for x,y in ((shift,small[0]),(flip,small[1])):
            def proj(z):
                return (z//n)*(n//2) + z%(n//2)
            assert all(proj(x[z]) == y[proj(z)] for z in range(len(states)))
    return shift,flip


def moves_without_test(d,n):
    # Independent formula using a single index for each sheet.
    def step(z):
        slot,t=divmod(z,n)
        return (slot+2)%(2*d)*n+(t+int(slot==2*d-2))%n
    def turn(z):
        slot,t=divmod(z,n)
        return ((slot^1) if slot in (2,3) else slot)*n+t
    return tuple(map(step,range(2*d*n))),tuple(map(turn,range(2*d*n)))


def cycles(shift):
    seen=set()
    count=Counter()
    for z in range(len(shift)):
        if z in seen:
            continue
        x=z
        length=0
        while x not in seen:
            seen.add(x)
            length+=1
            x=shift[x]
        assert x==z
        count[length]+=1
    return count


def reachable(shift,flip):
    todo=[0]
    seen={0}
    while todo:
        z=todo.pop()
        for x in (shift[z],flip[z]):
            if x not in seen:
                seen.add(x)
                todo.append(x)
    return seen


def check_group(d,n):
    shift,flip=moves(d,n)
    identity=tuple(range(len(shift)))
    todo=deque([identity])
    winding={identity:0}
    while todo:
        g=todo.popleft()
        for step,amount in ((shift,1),(flip,0)):
            target=tuple(step[x] for x in g)
            a=(winding[g]+amount)%(d*n)
            if target not in winding:
                winding[target]=a
                todo.append(target)
            else:
                assert winding[target]==a
    assert len(winding)==d*(2**d)*n**(d+1)
    assert set(winding.values())==set(range(d*n))
    stabilizer=[g for g in winding if g[0]==0]
    assert len(winding)==2*d*n*len(stabilizer)
    assert {winding[g] for g in stabilizer}==set(range(0,d*n,d))
    assert any(any(g[i]!=i for i in identity) for g in stabilizer)
    # Core is trivial inside this faithful image. Track its order upstairs.
    kernel=[g for g in winding if all(g[i]//n==i//n for i in identity)]
    assert len(kernel)==n**(d+1)
    for g in kernel:
        assert all(g[z]%n == (g[z//n*n]+z%n)%n for z in identity)
        assert len({(g[i]+g[i+n])%n for i in range(0,2*d*n,2*n)})==1
    print('group d',d,'n',n,'order',len(winding),'old-label kernel',len(kernel),
          'stabilizer winding residues',len({winding[g] for g in stabilizer}))


def check_sheets(d,n):
    shift,flip=moves(d,n)
    assert (shift,flip)==moves_without_test(d,n)
    assert len(reachable(shift,flip))==2*d*n
    counts=cycles(shift)
    assert counts==Counter([d*n]+[d]*n)
    b=sum(counts.values())
    # At m=2 the omitted crossing leaves one table per cycle. The crossing
    # equates a single evaluation in all tables by connectedness.
    print('sheets',len(shift),'shift cycles',b,'grid dimension',289*b-(b-1))


def mul(x,y):
    a=0
    while y:
        if y&1:
            a^=x
        x<<=1
        if x&64:
            x^=67   # X^6 + X + 1
        y>>=1
    return a


def field_test():
    F=range(64)
    inverse={a:next(b for b in F if mul(a,b)==1) for a in range(1,64)}
    values=[1]*64
    for _ in range(50):
        s=0
        for v in values:
            s^=v
        assert s==0
        values=[mul(v,x) for x,v in enumerate(values)]
    nodes=range(1,35)
    for z in nodes:
        poly=[1]
        for v in nodes:
            if z==v:
                continue
            new=[0]*(len(poly)+1)
            for j,c in enumerate(poly):
                new[j]^=mul(c,v)
                new[j+1]^=c
            poly=[mul(c,inverse[z^v]) for c in new]
        assert len(poly)==34 and poly[-1]
        for x in nodes:
            y=0
            for c in reversed(poly):
                y=mul(x,y)^c
            assert y==int(x==z)
    print('64-element field, power sums 0 through 49 and 34 Lagrange indicators verified')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    field_test()
    for d,n in [(2,1),(2,2),(2,4),(2,8),(4,2),(4,4)]:
        check_group(d,n)
    for n in [1,2,4,8,16]:
        check_sheets(2048,n)
