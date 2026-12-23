"""Note 189. Exact finite checks on the two sides of the branching threshold.

Python 3.10+, standard library. Capital letters denote inverses.
The two large cases use concrete elementary inputs. Run with --full
to check both triangulations. No universal presentation is needed.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from sys import argv

LOOPS={'p':(0,1,2,0), 't':(0,1,3,0)}


def edge(i,j):
    assert i!=j
    return (i,j) if i<j else (j,i)


def inv(w):
    return w[::-1].swapcase()


def reduce_word(w):
    out=[]
    for s in w:
        if out and s==out[-1].swapcase():
            out.pop()
        else:
            out.append(s)
    return ''.join(out)


def walk(w):
    for l in w:
        loop=LOOPS[l.lower()]
        yield from (loop if l.islower() else loop[::-1])[:-1]


def sectors(w,start):
    path=bytearray(walk(w))
    m=len(path)
    assert m>=3
    for i,x in enumerate(path):
        j=(i+1)%m
        x1=path[j]
        y,y1=start+i,start+j
        assert x!=x1
        yield (y,x,x1),(y,y1,x1),(start+m,y,y1)


def build(words,show=False):
    # Keep triangles separately, checking BEFORE identifying unordered triples.
    old=Counter()
    faces=set()
    edge_faces=defaultdict(list)
    triangles=[]
    base=3 if all(l.lower()=='p' for w in words for l in w) else 4
    z=base
    for w in words:
        path=list(walk(w))
        old.update(edge(x,y) for x,y in zip(path,path[1:]+path[:1]))
        for sector in sectors(w,z):
            for tri in sector:
                tri=tuple(sorted(tri))
                assert len(set(tri))==3 and tri not in faces
                faces.add(tri)
                for e in combinations(tri,2):
                    edge_faces[e].append(len(triangles))
                triangles.append(tri)
        z+=len(path)+1
    m=3*sum(map(len,words))
    assert len(faces)==3*m and z==base+m+len(words)
    assert len(edge_faces)==len(old)+4*m
    assert all(len(v)==old.get(e,2) for e,v in edge_faces.items())
    if show:
        assert len(old)==(5 if base==4 else 3)
        assert min(old.values())>=3
        assert z-len(edge_faces)+len(faces)==1
        print(f'  V={z}, E={len(edge_faces)}, F={len(faces)}, branching={sorted(old.items())}')
    return z,triangles,edge_faces


class Forest:
    def __init__(self,n):
        self.root=list(range(n))

    def find(self,i):
        while i!=self.root[i]:
            self.root[i]=self.root[self.root[i]]
            i=self.root[i]
        return i

    def add(self,a,b):
        a,b=self.find(a),self.find(b)
        if a==b:
            return False
        self.root[a]=b
        return True


def inverse_letters(w):
    return [-x for x in reversed(w)]


def cancel(w):
    out=[]
    for x in w:
        if out and x==-out[-1]:
            out.pop()
        else:
            out.append(x)
    return out


def cyclic(w):
    w=cancel(w)
    while w and w[0]==-w[-1]:
        w=w[1:-1]
    return min(tuple(v[i:]+v[:i]) for v in (w,inverse_letters(w))
               for i in range(max(1,len(v))))


def recover(words):
    # Build only the unoriented triangles, then reconstruct the edge presentation.
    n,tris,inc=build(words,show=True)
    T=Forest(n)
    generators={}
    dual=Forest(len(tris))
    graph=defaultdict(list)
    r=0
    singular={(0,1),(1,2),(1,3)}
    def priority(e):
        return (len(inc[e])==2,e not in singular,e)
    for e in sorted(inc,key=priority):
        if T.add(*e):
            continue
        tag=len(generators)+1
        generators[e]=tag
        if len(inc[e])==2:
            a,b=inc[e]
            assert dual.add(a,b)
            graph[a].append((b,tag))
            graph[b].append((a,tag))
        else:
            r+=1
    assert len(generators)==len(tris) and r==len(words)
    rel=[[] for _ in tris]
    for i,(a,b,c) in enumerate(tris):
        for s,t in ((a,b),(b,c),(c,a)):
            g=generators.get(edge(s,t))
            if g is not None:
                rel[i].append(g if s<t else -g)

    # Eliminate the regular-edge generators from the leaves of the dual forest.
    seen=set()
    ans=[]
    for root in range(len(tris)):
        if root in seen:
            continue
        seen.add(root)
        order=[(root,None,None)]
        for v,p,_ in order:
            for w,gen in graph[v]:
                if w==p:
                    continue
                assert w not in seen
                seen.add(w)
                order.append((w,v,gen))
        for v,p,g in reversed(order[1:]):
            j,=[j for j,x in enumerate(rel[v]) if abs(x)==g]
            other=rel[v][j+1:]+rel[v][:j]
            assert all(abs(x)<=r for x in other)
            subst=inverse_letters(other) if rel[v][j]>0 else other
            k,=[k for k,x in enumerate(rel[p]) if abs(x)==g]
            if rel[p][k]<0:
                subst=inverse_letters(subst)
            rel[p]=cancel(rel[p][:k]+subst+rel[p][k+1:])
        ans.append(cyclic(rel[root]))
    letters={'p':-generators[(0,2)]}
    if r==2:
        letters['t']=-generators[(0,3)]
    ref=[cyclic([letters[x.lower()]*(1 if x.islower() else -1) for x in w]) for w in words]
    assert sorted(ans)==sorted(ref)
    mat=[[sum((x==j)-(x==-j) for x in w) for j in range(1,r+1)] for w in ans]
    det=mat[0][0] if r==1 else mat[0][0]*mat[1][1]-mat[0][1]*mat[1][0]
    assert abs(det)==1
    print(f'  Tietze elimination recovers {r} relator(s) up to cyclic reduction, rotation and inversion, |det|=1')


def verify_nontrivial():
    # x² = y³ = (xy^(-1))⁵ has a concrete nontrivial permutation image.
    p=[1,0,3,2,4]
    t=[2,1,4,3,0]
    def evaluate(w):
        sigma=list(range(5))
        for l in w:
            perm=p if l.lower()=='p' else t
            sigma=[perm[i] if l.islower() else perm.index(i) for i in sigma]
        return sigma
    words=['ppTTT','pp'+'tP'*5]
    assert all(evaluate(w)==list(range(5)) for w in words)
    assert evaluate('p')!=list(range(5))
    return words


def short():
    return 'PP'+'t'*182+'pp'+'T'*183


def small():
    # Arbitrary walks, including immediate reversals and repeated edges.
    words=[''.join(w) for size in range(1,4) for w in product('pPtT',repeat=size)]
    for a,b in product(words,repeat=2):
        build([a,b])
    print(f'{len(words)**2} ordered pairs of walks passed uniqueness and incidence checks')
    print('One loop, three branching edges, trivial group')
    recover(['ppP'])
    print('Five branching edges, fixed first word, simplified second word p')
    recover([short(),'p'])
    print('Five branching edges, independently certified nontrivial permutation image')
    recover(verify_nontrivial())


def conj(x,y):
    return reduce_word(inv(y)+x+y)


def comm(x,y):
    return reduce_word(inv(x)+inv(y)+x+y)


def full_words(nontrivial):
    # k = 2. Either R = [x, y], w = empty, or R = [xx, yy], w = x.
    # In both examples the two original relators
    # below use x = f1^-1 f2, y = f1^-1 f3, in the paper's indexing.
    b,ell='t','pp'
    a=conj(b,ell)
    U,V=reduce_word(a*91),b*61
    A=[conj(U,b*(i+1)) for i in range(6)]
    B=[conj(V,a*(i+1)) for i in range(6)]
    f=[comm(A[i],B[i]) for i in range(1,6)]
    orig=[reduce_word(inv(f[0])+f[j]) for j in (1,2)]
    pairs=[]
    for i,j in product(range(1,6),repeat=2):
        for y,z,g in product(('',B[i]),('',A[j]),(A[0],B[0],B[0]+A[0])):
            pairs.append((b*(i+1)+y,a*(j+1)+z+g))
    source=[x*2 if nontrivial else x for x in orig]
    for r in ['']+source+[comm(x,f[0]) for x in orig]:
        pairs.append((b,a+r))
    assert len(pairs)==305
    # Substitute ell = p^2 before reducing. This gives the same final
    # reduced word by the homomorphism property.
    test=comm(comm(orig[0] if nontrivial else '',f[3]),f[4])
    six=reduce_word(''.join(conj(test,(B[0]+A[0])*i) for i in range(6)))
    shifts=[a*i for i in range(91)]+[b*i for i in range(1,61)]
    middle=reduce_word(''.join(conj(six,s) for s in shifts))
    assert bool(middle)==nontrivial
    left,right=[],[]
    for j,(g,h) in enumerate(pairs):
        layer=comm(conj(U,g),conj(V,h))
        shift=ell*(len(pairs)-j)
        left.append(conj(conj(layer,inv(g)),inv(shift)))
        right.append(conj(conj(layer,inv(h)),shift))
    W=reduce_word(''.join(left+[middle]+right[::-1]))
    rel=reduce_word(('p'+W)*3+'PP')
    assert rel.count('p')-rel.count('P')==1
    assert rel.count('t')==rel.count('T')
    assert len(short())==369
    print(f'  layers={len(pairs)}, |W(t,p²)|={len(W)}, reduced relator lengths={len(short())}, {len(rel)}')
    return short(),rel


def full(nontrivial):
    tag='relators xx and yy, input word x' if nontrivial else 'relators x and y, empty input word'
    print('Full reduction for two generators, '+tag)
    words=full_words(nontrivial)
    start=4
    old=Counter()
    mtotal=0
    for word in words:
        m=3*len(word)
        # Every sorted face maps to the slot for its type and ring vertex
        # (or ring pair). Equal unordered triples necessarily have equal
        # slots. Separate discs use disjoint ranges of fresh labels.
        seen=bytearray(3*m)
        sides=bytearray(4*m)
        rim=bytearray(m)
        spokes=bytearray(m)
        for sector in sectors(word,start):
            (a,b,c),(d,e,f),(g,h,i)=map(sorted,sector)
            assert 0<=a<b<4 and start<=c<start+m
            assert 0<=d<4 and start<=e<f<start+m
            assert start<=g<h<start+m and i==start+m
            assert (e,f)==(g,h)
            j=c-start
            if f==e+1:
                k=e-start
            else:
                assert (e,f)==(start,start+m-1)
                k=m-1
            seen[j]+=1
            seen[m+k]+=1
            seen[2*m+k]+=1
            old[(a,b)]+=1
            sides[4*j+a]+=1
            sides[4*j+b]+=1
            sides[4*(e-start)+d]+=1
            sides[4*(f-start)+d]+=1
            rim[k]+=2
            spokes[g-start]+=1
            spokes[h-start]+=1
        assert seen.count(1)==3*m
        assert rim.count(2)==spokes.count(2)==m
        assert sides.count(2)==sides.count(0)==2*m
        start+=m+1
        mtotal+=m
    p=sum(w.lower().count('p') for w in words)
    t=sum(w.lower().count('t') for w in words)
    assert old=={(0,1):p+t,(0,2):p,(1,2):p,(0,3):t,(1,3):t}
    assert min(old.values())>=3
    V,E,F=start,5+4*mtotal,3*mtotal
    assert V-E+F==1
    print(f'  V={V}, E={E}, F={F}, Euler characteristic={V-E+F}')
    print(f'  branching={sorted(old.items())}')
    print(f'  {F} distinct unordered triangles, all {E-5} remaining edges of degree two')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    small()
    if '--full' in argv:
        full(False)
        full(True)
