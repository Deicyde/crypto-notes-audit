"""Check the full binary strings by equating positions without splitting blocks.

Input to triples is (left, right, pairs). Tokens are integer variables and the
letters 'a', 'b'. Each pair is an equality of lengths, in either orientation.
"""
from itertools import product


class Components:
    def __init__(self):
        self.parents = {}

    def find(self, a):
        parents = self.parents
        while a in parents:
            p = parents[a]
            if p in parents:
                parents[a] = parents[p]
            a = p
        return a

    def link(self, i, j):
        a, b = self.find(i), self.find(j)
        if a != b:
            self.parents[b] = a


def names(word):
    assert all(t in ('a','b') or (type(t) == int and t >= 0) for t in word)
    return [t for t in word if type(t) == int]


def triples(left, right, pairs):
    L, R, edges = list(left), list(right), []
    old = set(names(L))
    assert sorted(old) == sorted(names(L)) == sorted(names(R))
    c, groups = Components(), {}
    for i,j in pairs:
        assert i in old and j in old
        c.link(i,j)
    for i in sorted(old):
        groups.setdefault(c.find(i), []).append(i)
    b = max(old, default=-1)+1
    for members in groups.values():
        t = len(members)
        if t == 1:
            continue
        for i,u in enumerate(members):
            j = (i+1) % t
            xi, xj = b+2*i, b+2*j
            marker = list('aa' + 'b'*(i+1) + 'ab')
            L.extend([xi]+marker+[xj+1])
            R.extend([xj]+marker+[xi+1])
            edges.extend([(xi,u),(u,xi+1)])
        b += 2*t
    assert sorted(names(L)) == sorted(set(names(L))) == sorted(names(R))
    seen = set()
    for (x,u),(v,y) in zip(edges[::2], edges[1::2]):
        assert u == v and u in old and x not in old and y not in old
        assert x != y and seen.isdisjoint([x,u,y])
        seen.update([x,u,y])
    return L,R,edges


def satisfiable(instance, fixed):
    """Each unknown symbol is one node. Equal positions must have equal symbols."""
    L, R, edges = instance
    lengths = dict(fixed)
    for (x,u),(v,y) in zip(edges[::2],edges[1::2]):
        assert u == v
        lengths[x] = lengths[y] = fixed[u]
    def positions(side):
        for t in side:
            if type(t) == int:
                for i in range(lengths[t]):
                    yield (t,i)
            else:
                yield t
    left,right = list(positions(L)),list(positions(R))
    if len(left) != len(right):
        return False
    c = Components()
    for a,b in zip(left,right):
        c.link(a,b)
    return c.find('a') != c.find('b')


def main():
    if not __debug__:
        raise SystemExit('Enable assertions')
    count = accepted = 0
    for t in range(2,7):
        old = list(range(t))
        pairs = [(i,i+1) for i in range(t-1)]+[(0,0),(1,0),(1,0)]
        instance = triples(old,old,pairs)
        assert len(instance[2]) == 2*t
        for lens in product(range(5),repeat=t):
            actual = satisfiable(instance,dict(enumerate(lens)))
            assert actual == (len(set(lens)) == 1)
            count += 1
            accepted += actual
    print('One component | vectors',count,'accepted',accepted)
    count = 0
    for t in range(3,9):
        old = list(range(t))
        instance = triples(old,old,[(i,0) for i in old])
        for step in [1,5,11,27,50]:
            data = [step*i for i in range(t)]
            data = data[::2]+list(reversed(data[1::2]))
            for k in range(t):
                assert not satisfiable(instance,dict(enumerate(data[k:]+data[:k])))
                count += 1
    assert not satisfiable(triples(range(4),range(4),[(1,0),(1,2),(3,2)]),
                           dict(enumerate((1,10,2,9))))
    print('Unequal lengths with large gaps or valleys | rejected',count+1)
    # Old equation 2 a 7 = 7 a 2, plus shared suffix, loop and duplicate edges.
    instance = triples([2,'a',7,9,11,20,21],[7,'a',2,9,11,20,21],
                       [(2,9),(9,11),(11,2),(20,7),(7,20),(21,21)])
    count = accepted = 0
    for lens in product(range(4),repeat=6):
        a,b,c,d,e,_ = lens
        ok = satisfiable(instance,dict(zip((2,7,9,11,20,21),lens)))
        # A fixed-length solution to A a B = B a A always exists (all a).
        assert ok == (a == c == d and b == e)
        count += 1
        accepted += ok
    print('Multiple components and sparse names | vectors',count,'accepted',accepted)
    # Check the old suffix X b a^r = a^r b X through two linked equalities.
    count = accepted = 0
    for r in range(9):
        common = [0,1,'b']
        instance = triples(common+[2,'b']+['a']*r,common+['a']*r+['b',2],[(0,1),(2,0)])
        for a,b,k in product(range(14),repeat=3):
            actual = satisfiable(instance,{0:a,1:b,2:k})
            assert actual == (a == b == k and (k+1) % (r+1) == 0)
            count += 1
            accepted += actual
    print('Two varying runs | vectors',count,'accepted',accepted)


if __name__ == '__main__':
    main()
