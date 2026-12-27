"""Independent finite check for note 174. No Lean evaluation is used."""
from collections import Counter
from itertools import product

def encode_list(items):
    return "".join("1"+word for word in items) + "0"

def literal(v, positive):
    number = encode_list("0" for _ in range(v))
    return "1"+number+("100" if positive else "0")

def encode(formula):
    return encode_list(encode_list(literal(*l) for l in clause) for clause in formula)

def holds(f, x):
    return all(any(x[v] == sign for v,sign in c) for c in f)

def tail(i,j):
    return [[(0,True),(1,True),(i,True)],[(j,True),(4,True),(5,True)]]

def positive(a):
    return [(i,True) for i in range(a,a+3)]

def counts(f):
    return Counter(l for c in f for l in c)

def first_diff(a,b):
    return next(i for i,(u,v) in enumerate(zip(a,b),1) if u!=v)

common = [list(enumerate(v)) for v in product([False,True],repeat=3)][:-1]
s = common+tail(3,2)
u = common+tail(2,3)
answers = [sum(holds(f,x) for x in product([False,True],repeat=6)) for f in (s,u)]
assert answers == [3,0], answers
print(f"Satisfying assignments out of 64: S={answers[0]}, U={answers[1]}")
a,b = encode(tail(3,2)),encode(tail(2,3))
assert len(a)==len(b)==71 and first_diff(a,b)==22
print("Two-clause suffixes: 71 bits; first disagreement at position 22 (one-based)")
tested = 0
for k,m in product([0,1,8,101,4096], [0,1,2,7,16,40]):
    prefix = [positive(k+6+3*i) for i in reversed(range(m))]
    left,right = prefix+s, prefix+u
    assert counts(left)==counts(right)
    for f in [left,right]:
        assert len(f)==9+m
        assert len(set(map(frozenset,f)))==len(f)
        assert all(len(c)==len(set(v for v,_ in c))==3 for c in f)
        if k==0: assert set(v for c in f for v,_ in c)==set(range(6+3*m))
    A,B = encode(left),encode(right)
    bits = 229+9*m*m+(53+6*k)*m
    assert len(A)==len(B)==bits
    assert first_diff(A,B)==bits-49
    tested+=1
    if (k,m) in [(0,0),(0,40),(4096,1)]:
        print(f"k={k}, m={m}: {3*m+27} literals, {bits} bits, first difference at bit {bits-49}")
print(f"Matched {tested} pairs including consecutive and sparse variable names")
