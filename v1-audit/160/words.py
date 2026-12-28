"""Check the restricted language on the encoded words of two-variable formulas."""
from itertools import product

# The encodings of Bool, pairs, lists and binary names use preorder trees.
def enc(value):
    if isinstance(value, bool):
        return '100' if value else '0'
    if isinstance(value, list):
        return ''.join('1' + enc(x) for x in value) + '0'
    if isinstance(value, tuple):
        return '1' + enc(value[0]) + enc(value[1])
    return enc([bool(value >> j & 1) for j in range(max(1, value.bit_length()))])

# Independently recover the nested pairs from the bit string.
def decode(bits):
    it = iter(bits)
    def tree():
        return None if next(it) == '0' else (tree(), tree())
    def items(t):
        while t is not None:
            z,t = t
            yield z
    def bit(t):
        assert t in (None, (None,None))
        return t is not None
    def name(t):
        return sum(int(bit(d)) << j for j,d in enumerate(items(t)))
    q,m = tree()
    assert next(it,None) is None
    return ([(bit(b),name(x)) for b,x in items(q)],
            [[(name(x),bit(b)) for x,b in items(c)] for c in items(m)])

def check(word):
    q,m = decode(word)
    names = set(x for _,x in q)
    assert len(names) == len(q) and all(x in names for c in m for x,_ in c)
    def walk(i,vals):
        if i == len(q):
            return all(any(vals[x] == b for x,b in c) for c in m)
        universal,x = q[i]
        return (all if universal else any)(walk(i+1,{**vals,x:b}) for b in [False,True])
    yes = walk(0,{})
    ok = all(len(c) <= 3 for c in m) and all(p[0] != r[0] for p,r in zip(q,q[1:]))
    return yes,yes and ok

answers = {}
for a,b,x,y in product([False,True],repeat=4):
    phi = ([(a,0),(b,1)], [[(0,x),(1,y)]])
    word = enc(phi)
    assert decode(word) == phi
    answers[word] = check(word)
    assert answers[word] == (not (a and b), a != b)
    if (a,b,x,y) in [(False,False,True,True),(True,False,False,True)]:
        print((a,b,x,y),len(word),word,*answers[word])
assert len(answers)==16
print("distinct words",len(answers),"true",sum(a for a,_ in answers.values()),
      "true restricted",sum(b for _,b in answers.values()))
