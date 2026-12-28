"""Small exact and numerical tests of the finite-tape reduction. Python 3, no dependencies."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import cos, pi, sin, sqrt
from cmath import exp

if not __debug__:
    raise RuntimeError("enable Python assertions")

# States 0, 1, 2 mean return zero, return one and failure. Start at 3.
# g = silent jump, d = draw, q = read the indicated bit of the two-bit input.
# Each law gives the probability of drawing 1 before the boundary.
machines = [
    ("delay", Q(1, 2), (("g", 4), ("d", 5, 5), ("d", 6, 6), ("q", 0, 0, 1))),
    ("branch", Q(1, 3), (("q", 0, 4, 5), ("q", 1, 6, 7), ("q", 0, 2, 8),
                         ("d", 3, 0), ("g", 7), ("d", 9, 1), ("d", 2, 4))),
    ("renew", Q(2, 3), (("d", 3, 4), ("g", 5), ("q", 0, 3, 6),
                        ("d", 7, 5), ("q", 1, 1, 0))),
    ("cycle", Q(1), (("d", 4, 5), ("q", 0, 0, 1), ("d", 6, 3), ("q", 1, 2, 1))),
]
# D, R, L. Include the empty tape, no reads, exact and nontrivial ramps.
cases = [(0, 0, 2), (0, 3, 2), (1, 0, 2), (1, 2, 2), (2, 3, 2),
         (3, 1, 2), (4, 3, 3), (5, 2, 2), (5, 3, 7), (6, 3, 2), (8, 2, 3), (10, 2, 3)]
sign = (1, -1, 0)
stats = Counter()
tol = 1e-9


def direct(machine, x, tape, R):
    """Instruction interpreter. Record the state immediately after the final draw."""
    p, pos, reads, u, t = 3, 0, 0, 3, 0
    seen, hits = set(), []
    boundary = None
    while True:
        if pos == len(tape) and boundary is None:
            boundary = (reads, t, u, p)
        if p < 3:
            # A stopped machine takes dummy draws through the boundary.
            return sign[p], boundary or (reads, t, u, p), hits
        if (p, pos, reads) in seen:
            # A silent loop before the boundary becomes an absorbing failure.
            # A cycle in the zero tail leaves the recorded boundary unchanged.
            return 0, boundary or (reads, t, u, 2), hits
        seen.add((p, pos, reads))
        op, *args = machine[p]
        if op == "g":
            p = args[0]
        elif op == "q":
            if reads == R:
                return 0, boundary, hits
            p = args[1 + x[args[0]]]
            reads += 1
            if boundary is None:
                t, u = pos, p
                hits.append((reads, t, u))
        else:
            assert op == "d"
            if pos < len(tape):
                p = args[tape[pos]]
                pos += 1
            else:
                p = args[0]


def enumerate_words(machine, prob, x, D, R):
    scores, cuts, arrivals = Counter(), Counter(), Counter()
    for tape in product(range(2), repeat=D):
        stats["words"] += 1
        weight = prob ** sum(tape) * (1 - prob) ** (D - sum(tape))
        if not weight:
            continue
        ans, cut, hits = direct(machine, x, tape, R)
        scores[ans] += weight
        if cut is not None:
            cuts[cut] += weight
        for hit in hits:
            arrivals[hit] += weight
    assert sum(scores.values()) == 1
    return scores, cuts, arrivals


def silent(machine, p):
    seen = set()
    while p >= 3 and machine[p][0] == "g":
        if p in seen:
            return 2
        seen.add(p)
        p = machine[p][1]
    return p


def on_zeros(machine, x, p, budget):
    """Independent zero-tail evaluator. Restart cycle detection after each read."""
    for remaining in range(budget, -1, -1):
        seen = set()
        while True:
            p = silent(machine, p)
            if p < 3:
                return sign[p]
            if p in seen:
                return 0
            seen.add(p)
            op, *args = machine[p]
            if op == "q":
                if remaining == 0:
                    return 0
                p = args[1 + x[args[0]]]
                break
            p = args[0]
    raise AssertionError("unreachable")


def matrix(A):
    return [defaultdict(int) for _ in range(A)]


def multiply(X, Y):
    Z = matrix(len(X))
    for u, row in enumerate(X):
        for w, a in row.items():
            for v, b in Y[w].items():
                Z[u][v] += a*b
    return Z


def linear(terms, A):
    Z = matrix(A)
    for scale, X in terms:
        for u, row in enumerate(X):
            for v, a in row.items():
                Z[u][v] += scale*a
    return Z


def powers_and_ramp(machine, prob, D, h):
    A = len(machine)
    P = matrix(A)
    for u in range(A):
        w = silent(machine, u)
        if w < 3:
            P[u][w] = 1
        elif machine[w][0] == "d":
            for bit, mass in enumerate((1-prob, prob)):
                if mass:
                    P[u][machine[w][1+bit]] += mass
        # Query first means a zero row, even if the next instruction draws.
    powers = [[{v: 1} for v in range(A)]]
    for _ in range(D):
        powers.append(multiply(powers[-1], P))
    ramp = [matrix(A)]
    for d in range(1, D+1):
        ramp.append(linear(((Q(1, h), multiply(powers[i], powers[d-i]))
                            for i in range(h) if 1 <= d-i <= D), A))
        assert ramp[d] == linear([(Q(min(h, d), h), powers[d])], A)
    return powers, ramp


def segments(machine, x, powers, D):
    """All next-query transitions, including zero-delay queries. No total clock."""
    rows = [Counter() for _ in machine]
    for t in range(D):
        for u, row in enumerate(powers[t]):
            for p, mass in row.items():
                w = silent(machine, p)
                if w >= 3 and machine[w][0] == "q":
                    _, bit, lo, hi = machine[w]
                    rows[u][t, (lo, hi)[x[bit]]] += mass
    assert all(sum(row.values()) <= 1 for row in rows)
    return rows


def exact(machine, prob, x, D, R, L, h, powers, ramp):
    """Fractions throughout. Test the whole cut law, plus separate answer masses."""
    A = len(machine)
    scores, cuts, arrivals = enumerate_words(machine, prob, x, D, R)
    tail = [[on_zeros(machine, x, v, R-j) for v in range(A)] for j in range(R+1)]
    if not D:
        assert scores == Counter({tail[0][3]: 1})
        stats["empty"] += 1
        return
    rows = segments(machine, x, powers, D)
    hits = [Counter({(0, 3): 1})]
    observed, predicted = Counter(), Counter()
    split, softened = Counter(), Counter()
    for j in range(R+1):
        if j:
            nxt = Counter()
            for (t, p), a in hits[-1].items():
                for (delay, u), b in rows[p].items():
                    nxt[t+delay, u] += a*b
            hits.append(nxt)
        by_time = Counter()
        for (t, u), a in hits[j].items():
            if t >= D:
                continue
            if j:
                observed[j, t, u] = a
                by_time[t] += a
            d = D-t
            for v, b in powers[d][u].items():
                predicted[j, t, u, v] += a*b
                split[tail[j][v]] += a*b
            for v, b in ramp[d][u].items():
                softened[tail[j][v]] += a*b
        for t, mass in by_time.items():
            assert (t+1)*mass <= A*j
            stats["hits"] += 1
            stats["small"] += int(A*j < t+1)
    assert observed == arrivals and predicted == cuts
    # Paths exceeding R reads before the boundary never enter P^d.
    split[0] += 1 - sum(predicted.values())
    assert split == scores
    original = scores[1] - scores[-1]
    approx = softened[1] - softened[-1]
    loss = sum(predicted.values()) - sum(softened.values())
    assert abs(original-approx) <= loss <= Q(A*R*(R+1), 2*L)
    stats["changed"] += int(original != approx)
    stats["ramps"] += int(h > 1)
    return rows, hits, tail, original, approx


def polygon(m, shift, M):
    """Barycentric weights on two neighboring vertices and the center.
    Realize the center by two opposite vertices. This is a distribution of shifts."""
    index, rem = divmod((shift % M)*m, M)
    step = 2*pi/m
    phi = step*rem/M
    r = cos(pi/m)
    a, b = r*sin(step-phi)/sin(step), r*sin(phi)/sin(step)
    c = 1-a-b
    assert min(a, b, c) >= -tol
    weights = [(index, a), ((index+1) % m, b), (0, c/2), (m//2, c/2)]
    total = sum(max(0.0, v) for _, v in weights)
    assert abs(total-1) < tol
    return [(i, v/total) for i, v in weights if v > 0]


def modes(A, D, R, h, powers):
    """Floating point only. Compute Fourier weights via two matrix polynomials."""
    M, m = (R+3)*(D+1), 8*(R+1)
    vertices = [exp(2j*pi*i/m) for i in range(m)]
    roots = [exp(2j*pi*i/M) for i in range(M)]
    rho = cos(pi/m)
    assert rho**R >= 0.5
    data = []
    norms = matrix(A)
    for mode in range(M):
        z = [roots[(mode*t) % M] for t in range(max(R, 1)*D + 1)]
        X = linear(((z[i], powers[i]) for i in range(h)), A)
        Y = linear(((z[b], powers[b]) for b in range(1, D+1)), A)
        C = linear([(z[D].conjugate()/(M*h), multiply(X, Y))], A)
        for u, row in enumerate(C):
            for v, w in row.items():
                norms[u][v] += abs(w)
        shifts = [polygon(m, mode*t, M) for t in range(D)]
        for t, law in enumerate(shifts):
            assert abs(sum(vertices[q]*p for q, p in law) - rho*z[t]) < tol
        data.append((z, C, shifts))
    assert max(w for row in norms for w in row.values()) <= A*sqrt(D/h) + tol
    assert sum(sum(row.values()) for row in norms) <= A*A*sqrt(D/h) + tol
    # Check every supported endpoint pair and every possible sum, including
    # totals at or past D. Test before combining values with tail signs.
    for t in range(R*D + 1):
        d = D-t
        for u, row in enumerate(norms):
            for v in row:
                kernel = sum(z[t]*C[u][v] for z, C, _ in data)
                expected = min(h, d)/h * float(powers[d][u].get(v, 0)) if d > 0 else 0
                assert abs(kernel-expected) < tol
                stats["kernels"] += 1
    return data, vertices, rho


def numerical(rows, hits, tail, approx, D, data, vertices, rho):
    """Each input is checked individually. The state simulation stores no elapsed time."""
    m = len(vertices)
    inverse, late, late_norm, programmed = 0j, 0j, 0.0, 0.0
    for z, C, shifts in data:
        states = {(3, 0): 1.0}
        for j, layer in enumerate(hits):
            if j:
                nxt = defaultdict(float)
                for (p, q), a in states.items():
                    for (delay, u), b in rows[p].items():
                        for shift, chance in shifts[delay]:
                            nxt[u, (q+shift) % m] += a*float(b)*chance
                states = nxt
            assert len(states) <= len(rows)*m
            assert abs(sum(states.values()) - float(sum(layer.values()))) < tol
            wanted = defaultdict(complex)
            actual = defaultdict(complex)
            for (t, u), a in layer.items():
                wanted[u] += float(a)*z[t]
                for v, w in C[u].items():
                    term = float(a)*z[t]*w*tail[j][v]
                    inverse += term
                    if t >= D:
                        late += term
                        late_norm += abs(term)
            for (u, q), mass in states.items():
                actual[u] += mass*vertices[q]
                for v, w in C[u].items():
                    if not w:
                        continue
                    bias = (vertices[q]*(w/abs(w))).real*tail[j][v]
                    coin = (1+bias)/2
                    assert -tol <= coin <= 1+tol
                    programmed += mass*abs(w)*(2*coin-1)/(rho**j)
            for u in range(len(rows)):
                assert abs(actual[u] - (rho**j)*wanted[u]) < tol
            stats["layers"] += 1
    assert abs(inverse - float(approx)) < tol
    assert abs(programmed - float(approx)) < tol
    assert abs(late) < tol
    stats["late"] += int(late_norm > 1e-6)
    stats["numerical"] += 1


for name, prob, code in machines:
    machine = (None, None, None) + code
    for D, R, L in cases:
        h = (D+L-1)//L
        if D:
            powers, ramp = powers_and_ramp(machine, prob, D, h)
            data, vertices, rho = modes(len(machine), D, R, h, powers)
        else:
            powers, ramp = [], []
        for x in product(range(2), repeat=2):
            stats["exact"] += 1
            result = exact(machine, prob, x, D, R, L, h, powers, ramp)
            if result is None:
                continue
            rows, hits, tail, original, approx = result
            if (name, x, D, R, L) == ("delay", (0, 0), 3, 1, 2):
                assert (original, approx) == (1, Q(1, 2))
                stats["witness"] += 1
            numerical(rows, hits, tail, approx, D, data, vertices, rho)

assert stats["witness"] == 1 and stats["late"] > 0 and stats["small"] > 0
print("Exact: machines", len(machines), "parameter triples", len(cases), "inputs per triple", 4)
print("Exact: input cases", stats["exact"], "word enumerations including zero mass", stats["words"])
print("Exact: D=0", stats["empty"], "arrival bounds", stats["hits"], "below one", stats["small"], "h>1", stats["ramps"])
print("Exact: changed signed expectations", stats["changed"], "example D=3 R=1 L=2 x=00: 1 -> 1/2")
print("Numerical: nonempty-tape cases", stats["numerical"], "Fourier mode and layer checks", stats["layers"])
print("Numerical: kernel entries", stats["kernels"], "cases with nonzero absolute late terms cancelling", stats["late"])
print("Numerical: Fourier inversion, coefficient bounds, polygon means and output biases within 1e-9")
