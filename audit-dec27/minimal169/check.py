"""Small independent checks of the guarded two-subtree construction."""
from collections import Counter, defaultdict, deque
from itertools import product

if not __debug__:
    raise SystemExit("Enable Python assertions")


def holds(clause, a):
    return any(a[abs(l)] == (l > 0) for l in clause)


def put(a, lit, bit):
    a[abs(lit)] = bit == (lit > 0)


def clean(rows):
    return [tuple(dict.fromkeys(c)) for c in rows if not any(-x in c for x in c)]


def tseitin(constraints):
    """Tiny instance of the occurrence-wise truth-table construction.

    Name equal subformulas alike. Use only variables, NOT and AND here.
    """
    ids = {}
    rows = []

    def name(a):
        y = ids.setdefault(a, len(ids)+1)
        if type(a) is str:
            return y
        args = [name(t) for t in a[1:]]
        for values in product([False, True], repeat=len(args)):
            op = not values[0] if a[0] == "not" else all(values)
            rows.append(tuple(-i if b else i for i,b in zip(args,values)) +
                        (y if op else -y,))
        return y

    return [(name(c),) for c in constraints] + rows


def width(c, p):
    if len(c) == 2:
        return [(*c,p), (*c,-p)]
    if len(c) == 3:
        return [c]
    assert len(c) == 4
    return [(*c[:2],p), (-p,*c[2:])]


def test_width():
    checks = witnesses = 0
    for n in [2,3,4]:
        for signs in product([-1,1], repeat=n):
            c = tuple(i*signs[i-1] for i in range(1,n+1))
            p = n+1 if n < 4 else (n+1)*signs[2]
            pieces = width(c,p)
            for bits in product([False,True],repeat=n):
                a = dict(enumerate(bits,1))
                failures = set()
                for bit in [False,True]:
                    put(a,p,bit)
                    failures.add(tuple(i for i,row in enumerate(pieces) if not holds(row,a)))
                checks += 1
                assert (() in failures) == holds(c,a)
                if not holds(c,a):
                    assert failures == {(i,) for i in range(len(pieces))}
                    witnesses += len(failures)
    print(f"Signed width reductions 2,3,4 | projections {checks}, deletion choices {witnesses}")


class RUP:
    """Verify each proposed clause by reverse unit propagation, with no SAT solver."""

    def __init__(self, clauses):
        self.touches = defaultdict(list)
        self.count = 0
        self.units = []
        for c in clauses:
            self.add(c)

    def add(self, c):
        if len(c) == 1:
            self.units.append(c[0])
        for l in c:
            self.touches[l].append(c)

    def check(self, c):
        # Set the opposite of every literal and require a contradiction.
        pending = deque(self.units)
        pending.extend(-l for l in c)
        known = set()
        while pending:
            w = pending.popleft()
            if -w in known:
                break
            if w in known:
                continue
            known.add(w)
            for row in self.touches[-w]:
                if any(l in known for l in row):
                    continue
                live = [l for l in row if -l not in known]
                if not live:
                    return
                if len(live) == 1:
                    pending.append(live[0])
        else:
            raise AssertionError(("RUP failed", c))

    def derive(self, c):
        self.check(c)
        self.add(c)
        self.count += 1


class Example:
    def fresh(self, kind, meaning=0):
        i = len(self.kind) + 1
        self.kind[i] = kind
        # Zero denotes false. A positive index denotes an original formula.
        self.meaning[i] = meaning
        return i

    def copy_signed(self, v):
        u = self.fresh("chain", self.meaning[abs(v)])
        return u if v > 0 else -u

    def __init__(self, rows):
        self.kind, self.meaning = {}, {}
        self.source = clean(rows)
        assert all(1 <= len(c) <= 3 for c in self.source)
        self.copies = defaultdict(list)
        self.split = []
        for c in self.source:
            row = []
            for l in c:
                i = self.fresh("copy",abs(l))
                self.copies[abs(l)].append(i)
                row.append(i if l > 0 else -i)
            self.split.append(tuple(row))
        for ids in self.copies.values():
            if len(ids) > 1:
                self.split.extend((-a,b) for a,b in zip(ids,ids[1:] + ids[:1]))
        assert len(self.split) >= 2
        self.z, self.link = [], []
        left, right = [], []
        for c in self.split:
            z = self.fresh("z")
            self.z.append(z)
            right.append((-z,))
            if len(c) == 3:
                p = self.copy_signed(c[2])
                self.link.append(p)
                left.extend([(*c[:2],p),(-p,c[2],z)])
            else:
                left.append((*c,z))
        self.leaves, self.s, self.t = {}, {}, {}
        self.raw = []
        self.build("L",left)
        self.build("R",right)
        self.controls("")
        assert "L" not in self.leaves and "R" not in self.leaves
        self.final, self.enc = [], []
        for c, tag, v, idx in self.raw:
            assert len(set(map(abs,c))) == len(c)
            if len(c) == 2:
                p = self.fresh("pad")
            elif len(c) == 3:
                p = 0
            else:
                assert len(c) == 4
                p = self.copy_signed(c[2])
            pieces = width(c,p)
            self.enc.append((p, len(self.final), len(pieces)))
            self.final.extend(pieces)

    def build(self, path, leaves):
        self.s[path] = self.fresh("s")
        self.t[path] = self.fresh("t")
        if len(leaves) == 1:
            c = self.leaves[path] = leaves[0]
            self.raw.append(((*c,self.s[path]),"leaf",path,None))
            for l in c:
                self.raw.append(((-self.t[path],-l,self.s[path]),"literal",path,l))
        else:
            mid = len(leaves)//2
            self.build(path+"L",leaves[:mid])
            self.build(path+"R",leaves[mid:])
            self.controls(path)

    def controls(self, v):
        l,r = v+"L",v+"R"
        tail = (self.s[v],) if v else ()
        if v:
            self.raw.append(((-self.t[v],self.t[l],self.t[r]),"demand",v,None))
        self.raw.extend([
            ((-self.t[l],-self.t[r],*tail),"exclude",v,None),
            ((-self.s[l],self.t[r],*tail),"sibling",v,l),
            ((-self.s[r],self.t[l],*tail),"sibling",v,r)])

    def witness(self, tag, v, idx):
        # Off-path subtrees may be skipped completely. Keep their roots
        # unselected when the parent lies on the path to the omitted clause.
        a = {i:False for i in self.kind}
        for w in self.s:
            a[self.s[w]] = not v.startswith(w)
            a[self.t[w]] = v.startswith(w) or not v.startswith(w[:-1])
        if tag in ("leaf", "literal"):
            for l in self.leaves[v]:
                put(a,l,l == idx)
        elif tag == "demand":
            for w in self.s:
                if w != v and w.startswith(v):
                    a[self.s[w]] = a[self.t[w]] = False
            if v[0] == "L":
                for u in self.z + self.link:
                    put(a,u,True)
            assert all(holds(c,a) for w,c in self.leaves.items() if w.startswith(v[0]))
        elif tag in ("sibling","exclude"):
            for w in [v+"L",v+"R"]:
                a[self.s[w]] = True
                a[self.t[w]] = tag == "exclude" or idx == w
        else:
            raise AssertionError(tag)
        return a

    def deletion(self):
        counts = Counter()
        for omit,(_,tag,v,idx) in enumerate(self.raw):
            a = self.witness(tag,v,idx)
            assert [i for i,(c,*_) in enumerate(self.raw) if not holds(c,a)] == [omit]
            for (c,*_), (p,_,_) in zip(self.raw,self.enc):
                if len(c) == 4:
                    put(a,p,not holds(c[:2],a))
            p,start,length = self.enc[omit]
            for j in range(length):
                if p:
                    put(a,p,j == 1)
                # A full assignment with exactly the indicated final clause
                # false is a certificate for deletion of this occurrence.
                assert [i for i,c in enumerate(self.final) if not holds(c,a)] == [start+j]
                counts[tag] += 1
        assert sum(counts.values()) == len(self.final)
        return counts

    def projections(self):
        # Resolve the local transformations inside out, with literal copies
        # interpreted as their original names for the final extraction.
        rup = RUP(self.final)
        for c,*_ in self.raw:
            rup.derive(c)
        for v in sorted(self.s,key=len,reverse=True):
            if v not in self.leaves:
                for w in [v+"L", v+"R"]:
                    rup.derive((-self.t[w],self.s[v]))
            rup.derive((-self.t[v],self.s[v]))
        for v in sorted(self.s,key=len):
            rup.derive((-self.t[v],))
            rup.derive((-self.s[v],))
        for c in self.leaves.values():
            rup.derive(c)
        for c,z in zip(self.split,self.z):
            rup.derive((*c,z))
            rup.derive(c)
        reps = {k:v[0] for k,v in self.copies.items()}
        for c in self.source:
            rup.derive(tuple(reps[abs(l)] if l > 0 else -reps[abs(l)] for l in c))
        # Independent exhaustive check on the tiny extracted source.
        for bits in product([False,True],repeat=len(reps)):
            a = dict(zip(reps,bits))
            assert not all(holds(c,a) for c in self.source)
        return rup.count

    def denial(self):
        source = [frozenset(c) for c in self.source]
        projected = Counter()
        for c in self.final:
            assert len(c) == len(set(map(abs,c))) == 3
            support = set()
            true = False
            for l in c:
                meaning = self.meaning[abs(l)]
                if meaning == 0:
                    true |= l < 0
                else:
                    support.add(meaning if l > 0 else -meaning)
            assert any(set(map(abs,support)) <= set(map(abs,row)) for row in source)
            if not true and not any(-l in support for l in support):
                projected[frozenset(support)] += 1
        assert projected == Counter(source)

    def occurrences(self):
        total = Counter(abs(l) for c in self.final for l in c)
        assert total.keys() == self.kind.keys()
        limits = dict(copy=6, t=6, s=5, z=5, chain=4, pad=2)
        by_kind = {k:max((total[v] for v in total if self.kind[v]==k), default=0)
                   for k in limits}
        assert all(by_kind[k] <= limits[k] for k in limits)
        signed = Counter(l for c in self.final for l in c)
        assert max(total.values()) == 6
        assert max(signed.values()) == 4
        assert all(signed[x] and signed[-x] for x in total)
        return by_kind


def run(label, rows):
    e = Example(rows)
    assert len(e.final) == sum({1:14,2:16,3:25}[len(c)] for c in e.split) - 2
    assert len(e.final) <= 73*len(e.source) - 2
    e.denial()
    count = e.projections()
    limits = e.occurrences()
    deletions = e.deletion()
    print(f"{label} | input {len(rows)}, cleaned {len(e.source)}, split {len(e.split)}, "
          f"leaves {len(e.leaves)}, width-3 clauses {len(e.final)}, variables {len(e.kind)}")
    print(f"  RUP implications {count}, source assignments {2**len(e.copies)}, "
          f"one-false-clause witnesses {sum(deletions.values())} {dict(sorted(deletions.items()))}")
    print("  maximum occurrences", limits, "| maximum per sign 4")


test_width()
run("units", [(1,),(-1,)])
run("cleanup", [(1,1),(-1,),(-1,1,2),(2,),(-1,),(-3,)])
run("shared Tseitin", tseitin([("and","x","x"),("not","x"),"y"]))
run("all ternary signs", list(product([1,-1],[2,-2],[3,-3])))
