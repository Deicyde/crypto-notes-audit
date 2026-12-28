"""Exact certificates for the degree-one endpoint, with no external dependencies.

Truth-table bit x records the output at the assignment coded by x.
All interpolation, orbit and probability checks here use integer arithmetic.
"""
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path

if not __debug__:
    raise SystemExit('Run with assertions enabled')
C = json.loads(Path(__file__).with_name('certificates.json').read_text())


def face(n, f, i, b):
    low = (1 << i) - 1
    return sum((f >> ((x & low) | ((x & ~low) << 1) | (b << i)) & 1) << x
               for x in range(1 << (n - 1)))


def essential(n, f):
    return all(face(n, f, i, 0) != face(n, f, i, 1) for i in range(n))


def orbit(n, f):
    result = set()
    for p in permutations(range(n)):
        perm = [sum(((x >> i) & 1) << j for i, j in enumerate(p)) for x in range(1 << n)]
        for mask in range(1 << n):
            g = sum(((f >> (v ^ mask)) & 1) << j for j, v in enumerate(perm))
            result.update((g, g ^ ((1 << (1 << n)) - 1)))
    return result


def join(n, good):
    # Every possible ordered pair of opposite faces. For each of the other
    # 2(n-1) faces, test the corresponding pair of subfaces for membership.
    shift = 1 << (n-2)
    pairs = {face(n-1, f, i, b) for f in good for i in range(n-1) for b in (0, 1)}
    # For each subface value precompute the allowed other values.
    allowed = {v: set() for v in pairs}
    for f in good:
        allowed[f & ((1 << shift)-1)].add(f >> shift)
    low = sorted(good)
    rows = [[face(n-1, f, i, b) for i in range(n-1) for b in (0, 1)] for f in low]
    out = set()
    for a, u in zip(low, rows):
        tests = [allowed[t] for t in u]
        for b, v in zip(low, rows):
            for options, value in zip(tests, v):
                if value not in options:
                    break
            else:
                out.add(a | (b << (2*shift)))
    return out


def delete(A, i, j):
    return tuple(row[:j]+row[j+1:] for k, row in enumerate(A) if k != i)


@lru_cache(None)
def det(A):
    if not A:
        return 1
    return sum((-1)**j * v * det(delete(A, 0, j)) for j,v in enumerate(A[0]) if v)


def dot(a, b):
    return sum(x*y for x,y in zip(a, b))


def bases(n):
    N = 1 << n
    rows = [(1,)+tuple((x>>j)&1 for j in range(n)) for x in range(N)]
    for I in combinations(range(N), n+1):
        B = tuple(rows[i] for i in I)
        D = det(B)
        if D:
            adj = [[(-1)**(i+j) * det(delete(B,j,i)) for j in range(n+1)] for i in range(n+1)]
            assert all(dot(r,c) == D*(i==j) for i,r in enumerate(B) for j,c in enumerate(zip(*adj)))
            yield I, D, adj


def values(A):
    out = [A[0]]
    for a in A[1:]:
        out += [b+a for b in out]
    return out


def check_bound(n, f, bases, cert):
    y = [(f>>j)&1 for j in range(1 << n)]
    w = cert['weights']
    assert len(w) == len(y) and min(w) >= 0 and sum(w) > 0
    best = -1
    for I, D, adj in bases:
        b = [y[i] for i in I]
        c = [dot(row,b) for row in adj]
        result = values(c)
        assert all(result[i] == y[i]*D for i in I)
        best = max(best, sum(v for v,r,t in zip(w,result,y) if r == t*D))
    assert best == cert['limit']
    a = Fraction(best, sum(w))
    if a >= Fraction(2,3):
        law = cert['law']
        assert all(len(g)==n+2 and g[0]>0 and all(type(z) is int for z in g) for g in law)
        assert sum(g[0] for g in law) == sum(w)
        hits = [sum(g[0] for g in law if values(g[1:])[i] == y[i]) for i in range(len(y))]
        assert min(hits) == best
        if a > Fraction(2,3):
            assert sum(w) & (sum(w)-1) == 0
    else:
        assert 'law' not in cert
    return a


def classify():
    # All two-variable functions have an affine law at success >= 3/4.
    # Interpolate on three of the four points and randomize the omitted point.
    assert len(list(bases(2))) == 4
    good = set(range(16))
    checked = set()
    for n in (3,4,5,6):
        candidates = join(n,good)
        active = {f for f in candidates if essential(n,f)}
        remaining = active.copy()
        passed = candidates - active
        print('n', n, 'paired', len(good)**2, 'all faces pass',len(candidates),
              'essential candidates',len(active))
        if n <= 4:
            B = list(bases(n))
            count = 0
            accepted = []
            rejected = []
            while remaining:
                f = min(remaining)
                O = orbit(n,f)
                assert O <= remaining and f in O
                remaining -= O
                key = f'{n}:{hex(f)}'
                checked.add(key)
                a = check_bound(n,f,B,C[key])
                if a >= Fraction(2,3):
                    passed |= O
                    accepted.append(f'{hex(f)}:{a}')
                else:
                    rejected.append(a)
                count += 1
            print('  bases', len(B), 'orbits',count,'rejected',len(rejected),
                  'largest rejection certificate',max(rejected))
            print('  optimal success', ' '.join(accepted))
        elif n == 5:
            f = sum(1 << v for v in range(32) if v.bit_count()<=2)
            assert f == 0x117177f and active == orbit(5,f) and len(active)==32
            passed |= active
        else:
            assert not active
        print('  total passing',len(passed),'essential passing',len(passed & active))
        good=passed
    assert checked == set(C)


def majority():
    # For each nonconstant input the failures among the six affines
    # are one edge of K6. Every edge occurs twice on opposite inputs.
    errors=[]
    for x in range(32):
        w=x.bit_count()
        row=[1-((x>>i)&1) for i in range(5)]+[3-w]
        errors.append(tuple(j for j,a in enumerate(row) if a!=int(w<=2)))
    assert errors[0]==errors[-1]==(5,)
    assert all(errors[x]==errors[x^31] for x in range(32))
    assert Counter(errors[1:-1])==Counter({e:2 for e in combinations(range(6),2)})
    print('five bits: 15 error pairs, twice each, both endpoints miss only 3-weight')
    for B in range(1,1001):
        r, rem=divmod(B,6)
        extra=(rem+2)//3+(rem==3)
        # Two extra draws are the two constant functions.
        bound=max(r*len(e)+(1 if rem==2 else sum(i<rem for i in e)) for e in errors)
        assert bound==2*r+extra
    print('uniform laws: constructions for 1 through 1000 equiprobable draws verified')


def quad():
    # A short bounded-randomness example, independent of the rejection certificates.
    laws = [
        (1,'32104',0,2), (1,'42130',0,4), (2,'10243',1,3), (1,'42103',1,2),
        (2,'43120',1,4), (1,'24130',1,4), (1,'30421',0,3), (1,'40132',0,3),
        (1,'40312',1,2), (1,'32041',0,4), (1,'23041',0,4), (1,'41320',0,3),
        (1,'42310',1,3), (1,'41023',0,4)]
    assert sum(m for m,*_ in laws)==16
    errors=[]
    for x in range(32):
        bad=0
        for m,order,rev,j in laws:
            assert sorted(order)==list('01234')
            a,b,c,d,e=[((x>>int(i))&1)^rev for i in order]
            out={2:1-a*b-c*d,3:1+a*b-a*c-b*c,4:1+d-a*d-a*e-b*d-c*d-d*e}[j]
            if rev:out=1-out
            if out!=int(x.bit_count()<=2):bad+=m
        errors.append(bad)
    assert max(errors)==5
    print('16 equiprobable quadratics: maximum misses',max(errors),'at',errors.count(5),'inputs')


if __name__ == '__main__':
    classify()
    majority()
    quad()
