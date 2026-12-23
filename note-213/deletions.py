"""Independent finite checks for the Note 213 deletion proof. Python 3.10+."""
from itertools import combinations, combinations_with_replacement, product
from math import prod


class Group:
    """Direct product of nontrivial cyclic p-groups with numbered elements."""
    def __init__(self, p, orders):
        self.p = p
        self.q = max(orders)
        self.orders = orders
        self.name = ' x '.join(f'C{m}' for m in orders)
        vectors = list(product(*(range(m) for m in orders)))
        index = {v: i for i,v in enumerate(vectors)}
        self.all = frozenset(range(len(vectors)))
        self.zero = frozenset({0})
        self.add = [[index[tuple((a+b)%m for a,b,m in zip(v,w,orders))]
                     for w in vectors] for v in vectors]
        self.mul = [[index[tuple((k*a)%m for a,m in zip(v,orders))]
                     for v in vectors] for k in range(self.q+1)]
        self.cyclic = [frozenset(row[i] for row in self.mul) for i in self.all]

    def join(self, H, v):
        return frozenset(self.add[h][x] for h in H for x in self.cyclic[v])

    def subgroups(self):
        work = [self.zero]
        seen = set(work)
        for H in work:
            for v in self.all - H:
                larger = self.join(H,v)
                if larger not in seen:
                    seen.add(larger)
                    work.append(larger)
        return work

    def profile(self, A, B):
        """Compute d and cyclic orders of A/B directly by counting elements killed by p^j."""
        assert B <= A
        p = self.p
        ranks = []
        t = 1
        last = len(B)
        while last < len(A):
            t *= p
            curr = sum(self.mul[t][x] in B for x in A)
            r = 0
            while last < curr:
                last *= p
                r += 1
            assert last == curr
            ranks.append(r)
        ranks.append(0)
        orders = tuple(p**(j+1) for j in range(len(ranks)-1)
                       for _ in range(ranks[j]-ranks[j+1]))
        assert prod(orders) * len(B) == len(A)
        return sum(m-1 for m in orders), orders

    def check_counts(self):
        G = self.all
        sub = self.subgroups()
        profile = {H: self.profile(G,H) for H in sub}
        assert profile[self.zero][1] == self.orders
        flags = increases = barriers = 0
        for H in sub:
            if H == G:
                continue
            D, factors = profile[H]
            m = min(factors)
            f = 2*D - (m-1)
            assert 0 < f <= (2*len(factors)-1)*(self.q-1)
            for J in sub:
                if not J < H:
                    continue
                dE, e = profile[J]
                dC, _ = self.profile(H,J)
                assert (2*dE-(min(e)-1))-f >= 2*dC
                increases += int(min(e) > m)
                flags += 1
            # Find the exact divisibility of each nonzero quotient element
            # by testing membership in all p^s G + H.
            height = {}
            t = 1
            while t < self.q:
                for g in G:
                    for h in H:
                        height[self.add[self.mul[t][g]][h]] = t
                t *= self.p
            for v in G - H:
                dB, _ = profile[self.join(H,v)]
                assert D - (height[v]-1) + dB <= f
                barriers += 1
        print(f'{self.name}: {len(sub)} subgroups, {flags} strict flags '
              f'({increases} shortest-order increases), {barriers} moved-element tests')

    def check_pools(self):
        # Canonicalize an occurrence modulo sign only. Any sign change
        # translates the final subset-sum set and preserves generation.
        reps = sorted({min(v,self.mul[self.q-1][v]) for v in self.all - {0}})
        bases = []
        for B in combinations(reps,len(self.orders)):
            H = self.zero
            for v in B:
                H = self.join(H,v)
            if H == self.all:
                bases.append(B)
        pools = {tuple(sorted(v for B in BB for v in B))
                 for BB in combinations_with_replacement(bases,2*(self.q-1))}
        full = len(pools)
        for _ in range(self.q-1):
            pools = {pool[:i]+pool[i+1:] for pool in pools for i in range(len(pool))}
        for pool in pools:
            X = {0}
            for v in pool:
                X = X | {self.add[x][v] for x in X}
            assert X == self.all, (self.name,pool)
        if len(self.orders) == 1:
            assert len({self.mul[i][1] for i in range(self.q-1)}) == self.q-1
        print(f'{self.name}: {len(bases)} generating tuples up to order/sign, '
              f'{full} original pools, {len(pools)} after deleting {self.q-1}, all cover')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    print('Checking all quotient bounds and strict flags J < H < G')
    for p,orders in ((2,(2,2,2,2)),(2,(2,4)),(2,(4,4)),(2,(2,4,8)),
                     (2,(4,8)),(2,(8,8)),(3,(3,3,3)),(3,(3,9)),(3,(9,9)),
                     (3,(3,27)),(5,(5,5)),(5,(25,))):
        Group(p,orders).check_counts()
    print('Exhaustive minimal generating pools and all maximum-size deletions')
    for p,orders in ((2,(2,2,2)),(2,(4,)),(2,(8,)),(3,(9,)),(3,(3,3)),
                     (2,(2,4)),(2,(4,4))):
        Group(p,orders).check_pools()
