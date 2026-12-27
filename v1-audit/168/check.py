"""Replay on the pinned cube.py. Run python3 -B check.py /path/to/crypto-notes."""
import hashlib
import importlib.util
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
from random import Random
import sys

assert __debug__
sys.dont_write_bytecode = True
src = Path(sys.argv[1]) / 'notes/000168-unique-sink-query-lower-bound/code/cube.py'
assert hashlib.sha256(src.read_bytes()).hexdigest() == 'c9b71c9996386065af49f87c35fb6db81271a03e836112328420de15f6e85285'
spec = importlib.util.spec_from_file_location('cube', src)
cube = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cube)


def indicator(n, ones):
    return tuple(int(i in ones) for i in range(n))


class Pair:
    def __init__(self, P, h, L, i, d):
        self.h, self.level, self.P = h, L, P
        b = self.b = h * 16**L
        n = self.dimension = 4*P*b
        self.i, self.d = i, d
        self.blocks = [set(range(j*b, (j+1)*b)) for j in range(4*P)]
        self.A = self.blocks[:P]
        self.B = self.blocks[P:2*P]
        self.T = [set(range(j*b, j*b+h)) for j in range(P)]
        self.v = set.union(*self.T)
        self.Z = set(range(2*P*b, 2*P*b+h))
        self.Y = set(range(i*b+h, i*b+3*h-1))
        self.prefix = [s for j in [(i+t)%P for t in range(1,P)] for s in (self.A[j], self.B[j])]
        self.marker = min(self.B[i])
        self.sink = (self.v - self.T[i]) | self.Y | ({self.marker} if d else set())
        self.cache = {}

    def phase(self, name):
        # Use local indices as required by the upstream evaluator.
        if name not in self.cache:
            b = self.b
            m = self.dimension - sum(name)*b
            decoy = cube.Instance(self.level-1, m, self.h, seed=str(name))
            t = len(name)
            if all(j == 1 for j in name):
                r = len(self.prefix)
                assert t <= r+1
                Fst = (self.A[self.i] - self.T[self.i]) | (self.Z if self.d else self.T[self.i])
                omitted = set().union(*self.prefix[:t])
                if t == r+1:
                    omitted |= Fst
                live = [x for x in range(self.dimension) if x not in omitted]
                assert len(live) == m
                if t < r:
                    first, ones = [self.prefix[t]], self.v
                elif t == r:
                    first, ones = [Fst, self.B[self.i]], self.Y
                else:
                    first, ones = [self.B[self.i]], ({self.marker} if self.d else set())
                idx = {x:j for j,x in enumerate(live)}
                front = [idx[x] for group in first for x in sorted(group)]
                taken = set(front)
                order = front + [x for x in range(m) if x not in taken]
                bits = [int(x in ones) for x in live]
            else:
                order = list(range(m))
                bits = [0]*m
            assert sorted(order) == list(range(m))
            self.cache[name] = cube.Phase(bits, [order[j:j+b] for j in range(0,m,b)], decoy)
        return self.cache[name]

    def region(self, ones):
        return [j for j in range(self.P)
                if any(len((ones ^ self.v) & g) >= self.h for g in (self.A[j], self.B[j]))]

    def ask(self, ones):
        n = self.dimension
        vertex = indicator(n, ones)
        orig = cube.Run(self, vertex)
        # Independent evaluator of the Lean script on the all-ones phase path.
        # Other paths are only used for comparisons of the paper oracles.
        outgoing = frozenset(i for i, t in enumerate(orig.target) if t != vertex[i])
        high = int(''.join(str(1-int(x)) for x in orig.history).ljust(n, '0'), 2)
        val = (high << n) + sum(1 << (n-1-j) for j in outgoing)
        assert 0 <= val < 4**n
        return (val, outgoing), orig.history

    def lean(self, ones):
        n = self.dimension
        live = set(range(n))
        target = set()
        hist = []
        for group in self.prefix:
            mis = len((ones ^ self.v) & group)
            assert mis < self.h
            hist.append(0)
            target |= group & self.v
            live -= group
        Fst = (self.A[self.i] - self.T[self.i]) | (self.Z if self.d else self.T[self.i])
        heavy = int(len((ones ^ self.Y) & Fst) >= self.h)
        hist.append(heavy)
        target |= self.Y
        live -= Fst
        if heavy:
            assert len(ones & self.B[self.i]) < self.h
        elif self.d:
            target.add(self.marker)
        assert len((target ^ ones) & self.B[self.i]) < self.h
        hist.append(0)
        live -= self.B[self.i]
        assert len(live) == n//2
        hist.append(int(len(live & ones) >= self.h))
        pos = sum(2**(n-1-j) if bit else 1 for j,bit in enumerate(hist))
        out = frozenset(target ^ ones)
        val = (pos << n) + sum(1 << j for j in out)
        assert 0 <= val < 4**n
        return (val, out), ''.join(map(str,hist))


def replay(P, h, L):
    seen, sinks, paper = set(), set(), set()
    extra = 0
    for i in range(P):
        x, y = [Pair(P,h,L,i,d) for d in (0,1)]
        a, b = x.ask(x.v), y.ask(x.v)
        assert a == b and a[1] == '01'*(2*P-2)+'00010'
        assert a[0][1] == x.Y | x.T[i]
        paper.add(a[0])
        for z in (x,y):
            l, tag = z.lean(z.v)
            assert l[1] == a[0][1] and tag == '0'*(2*P-2)+'10'+str(z.d)
            seen.add(l)
            sinks.add(frozenset(z.sink))
            assert z.lean(z.sink)[0][1] == z.ask(z.sink)[0][1] == set()
            assert z.region(z.sink) == [i]
        assert y.ask(x.sink)[0][1] and x.ask(y.sink)[0][1]
        assert (x.marker in y.ask(x.sink)[0][1]) and x.marker not in x.ask(x.sink)[0][1]
        for j in range(P):
            u = Pair(P,h,L,j,0).sink
            answer0, history0 = x.ask(u)
            answer1, history1 = y.ask(u)
            head = history0[1:4*P-4:2]
            assert len(head) == 2*P-2 and head == history1[1:4*P-4:2]
            if i != j:
                assert answer0 == answer1
                extra += 1
                assert head.index("0") == 2*((j-i)%P-1)
            else:
                assert head == "1"*(2*P-2)

        if P <= 4:
            rng = Random(8192+i)
            probes = [x.v ^ {j} for j in range(x.dimension)] if x.dimension < 300 else []
            probes.extend(set(rng.sample(range(x.dimension), m)) ^ x.v
                          for m in range(0,40,2) for _ in range(3))
            for w in probes:
                if x.region(w) != [i]:
                    assert x.ask(w) == y.ask(w)
                    extra += 1
    assert len(seen) == len(sinks) == 2*P and len(paper) == P
    print(f"P={P} h={h} L={L} n={x.dimension}: {len(sinks)} sinks,"
          f" {len(paper)} paper and {len(seen)} Lean responses at v,"
          f" {extra} additional off-region comparisons")


def posterior():
    # Positions 0..4 of block 1 are occupied by the five forced coordinates.
    # Count all placements of j and k and maximize *before* and *after* the split.
    weights = [[0,0],[0,0]]
    for j,k in permutations(range(5,64),2):
        if j < 32 and (k < 16 or k >= 32):
            weights[int(k >= 32)][int(j >= 16)] += 1
    assert weights == [[110,176],[352,512]]
    def best(u,v):
        return max(v, u + F(v,3))
    den = sum(map(sum,weights))
    pooled = best(*map(sum,zip(*weights)))/den
    split = sum(best(*row) for row in weights)/den
    assert pooled == F(1037,1725) and split == F(1048,1725)
    print('P=h=L=1 conditional weights',weights,'optimal full-sink success times 2^16:',pooled,split)


if __name__ == '__main__':
    for args in [(2,1,1),(3,1,1),(4,2,1),(3,1,2),(35,1,1)]:
        replay(*args)
    posterior()
    # Compare the squared advantage of the two pure-state guesses to (1/6)^2.
    for P in range(2,101):
        overlap = F(P-2,P)
        assert (1-overlap**2)/4 == F(P-1,P**2)
        assert (F(P-1,P**2) < F(1,36)) == (P>=35)
    print('Quantum threshold: 34 pairs still suffice for a 2/3 guess, 35 do not.')
