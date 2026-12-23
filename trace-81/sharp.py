"""Finite checks for Sharp.md, using only the Python standard library."""
from math import comb
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O so that the checks are active.")


def projection_ranks(p, h):
    """Ranks before and after adjoining 1 in the (Q,Q) character in §3.

    All coefficients of (u+1)^k live in the prime field, where these ranks
    can be calculated without constructing F_q. Extension preserves rank.
    """
    q = h*h
    Q = q//p
    ranks = []
    for m, threshold in ((2, Q), (3, Q-h//p)):
        for b in (threshold-1, threshold):
            basis = {}

            def add(vector):
                while vector:
                    pivot = max(vector)
                    if pivot not in basis:
                        inv = pow(vector[pivot], -1, p)
                        basis[pivot] = {j: inv*v % p for j,v in vector.items()}
                        break
                    coeff = vector[pivot]
                    for j,v in basis[pivot].items():
                        val = (vector.get(j, 0)-coeff*v) % p
                        if val:
                            vector[j] = val
                        else:
                            vector.pop(j, None)
            # At level 2 the central coordinate is absent, so only k=0
            # is available. At level 3 try every polynomial power k<q.
            for k in range(1 if m==2 else q):
                if (Q-h*k) % (q-1) <= b:
                    add({j: v for j in range(k+1) if (v := comb(k,j) % p)})
                if (Q-k) % (q-1) <= b:
                    add({k: 1})
            old = len(basis)
            add({0: 1})
            assert len(basis) == old + (b < threshold)
            ranks.append((old, len(basis)))
    print(f"q={q}: (rank, augmented rank) at m=2 then m=3, below/at: {ranks}")


def walks(p, n, modulus):
    """Use literal 2x2 polynomial matrices, coefficients through z^3.

    Run each word in parallel with the walk obtained by tracing its steps.
    Evaluate entire lines over F_q, including zero and the original point.
    The three displayed witnesses only use coefficients below their level m.
    """
    q, h = p**n, p**(n//2)
    Q, ell = q//p, h//p
    field = range(q)
    digits = [[i//p**j % p for j in range(n)] for i in field]
    def encode(x):
        return sum((x[j] % p)*p**j for j in range(n))
    def times(a,b):
        z = [0]*(2*n-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                z[i+j] += x*y
        for k in reversed(range(n, 2*n-1)):
            for j,v in enumerate(modulus):
                z[k-n+j] -= z[k]*v
        return encode(z)
    plus = [[encode([u+v for u,v in zip(x,y)]) for y in digits] for x in digits]
    mul = [[times(x,y) for y in digits] for x in digits]
    neg = [plus[x].index(0) for x in field]
    assert all(len(set(mul[x]))==q for x in range(1,q))
    powers = [[1]*q]
    for _ in range(q-1):
        powers.append([mul[x][powers[-1][x]] for x in field])
    def total(xs):
        t = 0
        for x in xs:
            t = plus[t][x]
        return t
    tau = [total(powers[p**j][x] for j in range(n)) for x in field]
    assert set(tau)==set(range(p))
    assert all(tau.count(j)==Q for j in range(p))
    z0, z1 = (0,0,0,0), (1,0,0,0)
    identity = ((z1,z0),(z0,z1))

    def step(g, direction, arg):
        # direction 0 is a row: column 1 gets z*arg^h times column 0.
        # direction 1 is a column: column 0 gets z*arg times column 1.
        k = arg if direction else powers[h][arg]
        new = []
        for row in g:
            unchanged, old = row[direction], row[1-direction]
            changed = (old[0],)+tuple(plus[old[j]][mul[k][unchanged[j-1]]] for j in (1,2,3))
            new.append((changed,unchanged) if direction else (unchanged,changed))
        return tuple(new)

    def swap(g):
        return tuple(tuple(tuple(powers[h][x] for x in cell)
                           for cell in reversed(row)) for row in reversed(g))

    def witness(g, xi):
        x = powers[h][g[0][1][1]]
        y = g[1][0][1]
        t, c = g[0][0][2], neg[g[1][1][2]]
        assert t == plus[c][mul[powers[h][x]][y]]
        v = g[1][0][3]
        w = plus[v][mul[c][y]]
        assert (xi[0][1][1],xi[1][0][1]) == (tau[x],tau[y])
        cp, tp = neg[xi[1][1][2]], xi[0][0][2]
        assert tp == plus[cp][mul[tau[x]][tau[y]]]
        r0 = mul[plus[tau[x]][neg[powers[Q][x]]]][tau[y]]
        c0 = mul[powers[Q][x]][plus[tau[y]][neg[powers[Q][y]]]]
        r3 = plus[r0][mul[powers[ell][t]][powers[Q-ell][y]]]
        c3 = plus[c0][neg[mul[powers[ell][c]][powers[Q-ell][y]]]]
        r4 = plus[r3][mul[powers[ell][v]][powers[Q-2*ell][y]]]
        c4 = plus[c0][neg[mul[powers[ell][w]][powers[Q-2*ell][y]]]]
        ans = (tp,plus[cp][c3],plus[cp][c4])
        assert ans == (tp,plus[tp][neg[r3]],plus[tp][neg[r4]])
        return ans

    def degree(values):
        # For i>0 the field sum against t^(q-1-i) is minus coefficient i.
        for i in reversed(range(1,q)):
            if total(mul[x][y] for x,y in zip(values,powers[q-1-i])):
                return i
        return 0

    # Multiply the trace component on the left by the actual commutator.
    comm = identity
    for i,s in ((0,1),(1,1),(0,neg[1]),(1,neg[1])):
        comm = step(comm,i,s)
    assert comm[0][0][2]==1 and comm[1][1][2]==neg[1]
    rng = Random(q)
    high = [[0]*3 for _ in (0,1)]
    count = 32
    limits = [[0,Q//p,Q//p],[Q,Q-ell,Q-2*ell]]
    for _ in range(count):
        g, xi, shifted = identity, identity, comm
        for i in range(18):
            t = rng.randrange(q)
            g = step(g,i%2,t)
            xi = step(xi,i%2,tau[t])
            shifted = step(shifted,i%2,tau[t])
        for direction in (0,1):
            lines = [[],[],[]]
            swapped = [[],[],[]]
            for s in field:
                a = step(g,direction,s)
                d = step(xi,direction,tau[s])
                ds = step(shifted,direction,tau[s])
                raw, offset = witness(a,d), witness(a,ds)
                dual = [neg[x] for x in witness(swap(a),swap(d))]
                dual_offset = [neg[x] for x in witness(swap(a),swap(ds))]
                assert list(offset)==[plus[1][x] for x in raw]
                assert dual_offset==[plus[1][x] for x in dual]
                for k in range(3):
                    lines[k].append(raw[k])
                    swapped[k].append(dual[k])
            for k in range(3):
                actual = degree(lines[k])
                high[direction][k] = max(high[direction][k],actual)
                assert actual <= limits[direction][k]
                assert degree(swapped[k]) <= limits[1-direction][k]
    assert high == limits
    print(f"q={q}: {count} word pairs, {2*count} complete lines, m=2,3,4.")
    print(f"  Maximum (row,column) degrees: {list(zip(*high))}.")
    print(f"  Both commutator differences +1 at all {2*count*q} tested parameters.")


if __name__ == "__main__":
    for p,h in ((2,8),(3,9),(2,16),(5,25),(3,27)):
        projection_ranks(p,h)
    walks(2,6,(1,1,0,0,0,0))  # T^6 + T + 1
    walks(3,4,(2,1,0,0))      # T^4 + T + 2
