"""Independent finite tests for the one-hole, ordered-pair and matching arguments."""
from hashlib import sha256
from itertools import product
from math import lcm
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable Python assertions")
here = Path("Pump.lean").read_text(encoding="utf8").splitlines()
assert len(sys.argv) in (1,2)
for src,start,end,local,digest in [
    ("Definitions.lean",10,53,7,"35bb62279ff7d0fc0b3647506ef5c1a721363fbdda33212e24aaf64bbb575ea0"),
    ("Definitions.lean",85,93,51,"75f45fbdb95531a9a7dba2b954e411c27efd6a01d31f48ba7e37070fe3fa6da6"),
    ("Background/Substitution.lean",7,28,61,"c2770be723e787df3dd81c1739d3592f20530f1e59e09e712d427e63eedcbf56"),
]:
    body = here[local-1:local+end-start]
    assert sha256("\n".join(body).encode()).hexdigest() == digest
    if len(sys.argv) == 2:
        path=Path(sys.argv[1]) / "notes/000192-word-equations-length-undecidable/lean/WordEquations" / src
        assert path.read_text(encoding="utf8").splitlines()[start-1:end] == body


def words(d):
    return tuple("".join(s) for i in range(d+1) for s in product("ab",repeat=i))


def insert(p,r):
    if len(p) > len(r):
        p,r = r,p
    assert r.startswith(p)
    return r[len(p):] or "a"


single = [0,0,0]
for P,Q,R,S in product(words(3),repeat=4):
    if len(P)+len(Q) != len(R)+len(S):
        continue
    for X in words(4):
        if P+X+Q != R+X+S:
            continue
        V = insert(P,R)
        assert len(V) == max(1,abs(len(P)-len(R)))
        single[(len(P)>len(R))-(len(P)<len(R))+1] += 1
        for k in (0,1,2,7):
            Y = V*k + X
            assert len(Y) == len(X)+k*len(V)
            assert P+Y+Q == R+Y+S
print("One free variable | solutions by shorter, equal, longer left prefix",*single)

pair = count = 0
for P,M,Q,R,N,S in product(words(2),repeat=6):
    if len(P+M+Q) != len(R+N+S):
        continue
    for X,Y in product(words(2),repeat=2):
        if len(X) != len(Y) or P+X+M+Y+Q != R+X+N+Y+S:
            continue
        pair += 1
        U,V = insert(P,R),insert(P+X+M,R+X+N)
        count += len(U)!=len(V)
        m=lcm(len(U),len(V))
        x=U*(m//len(U))+X
        T=insert(P+x+M,R+x+N)
        assert len(T)==len(V)
        y=T*(m//len(T))+Y
        assert P+x+M+y+Q == R+x+N+y+S and len(x)==len(y)==len(X)+m
assert count
print("Ordered pair | solutions",pair,"different initial periods",count)


def matchings(names):
    if not names:
        yield ()
        return
    x,tail=names[0],names[1:]
    yield from matchings(tail)
    for k,y in enumerate(tail):
        for rest in matchings(tail[:k]+tail[k+1:]):
            yield ((x,y),)+rest


def value(side,env):
    return "".join(env.get(t,t) for t in side)


def holds(E,env):
    return value(E[0],env) == value(E[1],env)


def consistent(C,env):
    return all(len(env[u])==len(env[v]) for u,v in C)


# External U,V,W followed by a gadget on X,Y. Check all matchings and
# both orders in that gadget. Vary the initial lengths, including zero.
patterns = [a+x+b+y+c for a,b,c in product(words(1),repeat=3) for x,y in ("XY","YX")]
cases = list(matchings("UVWXY"))
assert len(cases)==26
tally=[0,0,0]
for E in product(patterns,repeat=2):
    if len(E[0]) != len(E[1]):
        continue
    for X,Y in product(words(1),repeat=2):
        if not holds(E,{"X":X,"Y":Y}):
            continue
        for d in (0,1,2):
            env={"U":"b"*d,"V":"a"*d,"W":"b"*d,"X":X,"Y":Y}
            for C in cases:
                if not consistent(C,env):
                    continue
                p = next((y for x,y in C if x=="U"),"U")
                T = insert(*(value(side.split(p)[0],env) for side in E)) if p in "XY" else "a"
                after=env.copy()
                after["U"]=after[p]=T*5+env[p]
                assert holds(E,after) and consistent(C,after)
                assert len(after["U"])>4 and min(len(after["V"]),len(after["W"]))==d
                assert all(after[q]==env[q] for q in env if q not in ("U",p))
                tally[0 if p=="U" else (1 if p in "VW" else 2)] += 1
assert all(tally)
print("Tautology plus gadget | matching patterns",len(cases),"free, external, internal cases",*tally)
