"""Replay two discs as cyclic word rewrites. Capital letters denote inverses."""
from collections import Counter
from itertools import product

def inv(s):
    return s[::-1].swapcase()

def cyclic(s):
    return min((s[i:]+s[:i] for i in range(len(s))), default="")

def reduce_word(s):
    stack = []
    for c in s:
        if stack and inv(c) == stack[-1]:
            stack.pop()
        else:
            stack.append(c)
    while len(stack)>1 and stack[0]==inv(stack[-1]):
        stack = stack[1:-1]
    return cyclic(''.join(stack))

R = ["", "abaBAB", "uvuVUV", "ubA", "taTVUVUVU", "aa", "uuu"]

def replay(start, steps, allowed):
    state = reduce_word(start)
    counts = Counter()
    for word, replacement, signed in steps:
        assert reduce_word(word) == state and abs(signed) in allowed
        relator = R[abs(signed)]
        if signed < 0:
            relator = inv(relator)
        assert cyclic(word[0]+inv(replacement)) == cyclic(relator)
        state = reduce_word(replacement+word[1:])
        counts[signed] += 1
    assert not state
    used = sorted(set(map(abs,counts)))
    targets = []
    for p in [2,3,5,7]:
        kernel = [v for v in product(range(p), repeat=len(used)) if any(v)
                  and all(sum(k * (R[i].count(c)-R[i].count(inv(c)))
                              for i,k in zip(used,v)) % p == 0 for c in "abuvt")]
        if kernel:
            targets.append((p,kernel))
    print(start, len(steps), "faces, signed labels", dict(sorted(counts.items())))
    print("rows", used, "nonzero relations at primes through 7", targets)
    return targets

cube = [
    ("uuu","aB",3), ("uuaB","aB",3), ("uaBaB","aB",3),
    ("BaBaBa","ABAba",1), ("aaBaBBAb","A",5), ("BB","ABAba",1),
    ("ABAbaB","bABAb",1), ("AA","a",-5),
]
square = [
    ("aa","Tuvuvuvt",4), ("aTuvuvuvt","Tuvuvuvt",4),
    ("uvuvuvuvuvuv","VuvuV",-2), ("vuvuvuvuuvuu","uvuVU",-2),
    ("vuvuuvuuuvuu","uvuVU",-2), ("uuuvuuuvuuuv","UU",6),
    ("uuuvuuuvv","VuvuV",-2), ("vuvuVuuvuuu","uvuVU",-2),
    ("uuvuuuuvuuV","UU",6), ("uuuuvuuVUv","UU",6),
    ("UvuvuuV","vuVUV",-2), ("uuu","UU",6),
]

if __name__=="__main__":
    assert __debug__
    assert replay("uuu",cube,{1,2,3,4,5}) == [(2,[(0,0,1)])]
    assert replay("aa",square,{1,2,3,4,6}) == [(3,[(0,0,1),(0,0,2)])]
