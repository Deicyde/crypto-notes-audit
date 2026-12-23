"""Independent finite checks for Note 213. Standard Python 3.10+, no solver."""
from itertools import product, combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import lru_cache

def projective(p, n):
    m, delta = p-1, p//2
    forms = [v for v in product(range(p), repeat=n) if next((x for x in v if x), 0) == 1]
    assert n in (2,3)
    ids = range(len(forms))
    # Codimension-one subspaces indexed by projective normal vectors.
    perpendicular = [tuple(i for i,v in enumerate(forms) if sum(a*b for a,b in zip(u,v))%p == 0)
                     for u in forms]
    @lru_cache(None)
    def expand(pool):
        if not pool:
            return {(0,)*n: 1}
        ans = Counter()
        for exponents, coeff in expand(pool[:-1]).items():
            for j,c in enumerate(forms[pool[-1]]):
                if c and exponents[j] < m:
                    mon = list(exponents)
                    mon[j] += 1
                    ans[tuple(mon)] += c*coeff
        return {k:c%p for k,c in ans.items() if c%p}
    def pack(pool):
        return sum(1 << (4*i) for i in pool)
    uniform = (2*n-1)*m-delta
    boundary = uniform - int(n>=3 and p%2==1)
    assert n*m <= boundary < 16  # four bits per multiplicity, no carries
    tops = [pack(u) for u in combinations_with_replacement(ids,n*m)
            if expand(u).get((m,)*n)]
    for length in sorted({uniform, boundary, boundary-1},reverse=True):
        extra = [pack(u) for u in combinations_with_replacement(ids,length-n*m)] if length >= n*m else []
        covered = {c+d for c in tops for d in extra}
        total = eligible = bad = 0
        example = None
        for pool in combinations_with_replacement(ids,length):
            total += 1
            counts = [0]*len(forms)
            for i in pool:
                counts[i] += 1
            if n == 3 and length-max(counts) < 3*m-delta:  # codimension-two lines
                continue
            if any(length-sum(counts[i] for i in h)<m for h in perpendicular):
                continue
            eligible += 1
            if pack(pool) not in covered:
                bad += 1
                if example is None:
                    example = tuple(forms[i] for i in pool)
        print(f"p={p} n={n} length={length} total={total} lower-codimension tests passed={eligible} missing top={bad}")
        if length >= boundary:
            assert eligible and not bad
        if example:
            print("  one below the boundary:", example)


def prescribed_basis_four():
    # In coordinates of a prescribed first basis, need four other factors
    # with nonzero squarefree coefficient, equal to the 4 x 4 permanent.
    points = [v for v in product(range(3),repeat=4) if next((a for a in v if a),0)==1]

    def invertible(basis):
        rows = [list(v) for v in basis]
        for i in range(4):
            pivot = next((j for j in range(i,4) if rows[j][i]),None)
            if pivot is None:
                return False
            rows[i], rows[pivot] = rows[pivot], rows[i]
            for j in range(i+1,4):
                scale = rows[j][i]*rows[i][i]  # self-inverse pivot in F3
                rows[j] = [(x-scale*y)%3 for x,y in zip(rows[j],rows[i])]
        return True

    def zero_cofactors(u,v,w):
        for i,j,k in combinations(range(4),3):
            c = (u[i]*(v[j]*w[k]+v[k]*w[j]) + u[j]*(v[i]*w[k]+v[k]*w[i])
                 + u[k]*(v[i]*w[j]+v[j]*w[i]))
            if c%3:
                return False
        return True

    bases = 0
    exceptions = []
    for basis in combinations(points,4):
        if invertible(basis):
            bases += 1
            if all(zero_cofactors(*t) for t in combinations(basis,3)):
                exceptions.append(basis)
    assert bases == 63180 and len(exceptions) == 3
    print("F3 rank 4: 63180 projective unordered bases, all 3x3 permanents zero only for")
    for basis in exceptions:
        print(" ",basis)
    for first,second in product(exceptions,repeat=2):
        plus = [v for v in first + second if 2 not in v]
        assert len(plus) == 4
        permanent = sum(plus[0][i]*plus[1][j]*plus[2][k]*plus[3][l]
                        for i,j,k,l in permutations(range(4)))
        assert permanent == (4 if first==second else 2)
    print("F3 rank 4: all nine ordered exceptional pairs pass")

# F_4 = F_2[w]/(w^2+w+1). Encode 1,w,w+1 as 1,2,3. Addition is XOR.
def times(a,b):
    c = (a if b&1 else 0) ^ (a << 1 if b&2 else 0)
    return c ^ (7 if c&4 else 0)

def expand4(lines):
    data = {(0,0):1}
    for u in lines:
        out = Counter()
        for (i,j), c in data.items():
            if i<3:
                out[i+1,j] ^= times(c,u[0])
            if j<3:
                out[i,j+1] ^= times(c,u[1])
        data = {k:v for k,v in out.items() if v}
    return data

def gap4():
    x,y = (1,0),(0,1)
    pool = [x, x, (1,1), (1,2), (1,3), y, y]
    assert len(pool)==7 and max(Counter(pool).values())<=4
    levels = [0]*7
    def legal(i):
        source = levels[i]
        above = [v for j,v in enumerate(pool) if levels[j] == source+1] + [pool[i]]
        earlier = {v for j,v in enumerate(pool) if levels[j] < source}
        # Normalized distinct directions in dimension two are independent.
        if len(earlier) >= 2:
            return False
        if len(earlier) == 1:
            return len(above) <= 3 and not any(v in earlier for v in above)
        return bool(expand4(above))
    for step, i in enumerate((2,3,4,5,6,5,6,0,1)):
        assert legal(i) and not any(levels[j]<levels[i] and legal(j) for j in range(7))
        levels[i]+=1
        if step < 8:
            assert set(levels) == set(range(max(levels)+1))
    assert levels == [1,1,1,1,1,2,2]
    assert expand4(pool[:5]) == {(2,3):1} and not expand4(pool[:5]+[y])
    # Difference of factors at indices 0 and 2 is y. Reserve 1,3,4 and include 5,6.
    values = [expand4([pool[i] for i in (1,3,4,5,6,j)]).get((3,3),0) for j in (0,2)]
    assert values[0] ^ values[1] == 1
    print("F4 gap: nine lowest-source moves; direct extension zero; two expansion coefficients",values)

def mixed():
    group = list(product(range(4),range(2)))
    # Projective directions mod 2 are just the three nonzero vectors.
    lifts = [(x,y) for x,y in group if (x%2,y)!=(0,0)]
    def top(u):
        # Exact support under the product of group-ring differences in F_2.
        support = {(0,0)}
        for a,b in u:
            support ^= {((x+a)%4,(y+b)%2) for x,y in support}
        assert not support or support == set(group)
        return bool(support)
    good = {u for u in combinations_with_replacement(lifts,4) if top(u)}
    count = 0
    for pool in combinations_with_replacement(lifts,9):
        if max(Counter((x%2,y) for x,y in pool).values()) > 6:
            continue
        assert any(u in good for u in combinations(pool,4))
        count += 1
    print(f"C4 x C2: {count} nine-occurrence pools tested, all contain a full product of length four")

if __name__ == "__main__":
    projective(2,3)
    projective(3,2)
    projective(3,3)
    prescribed_basis_four()
    gap4()
    mixed()
