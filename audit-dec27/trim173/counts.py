"""Compute the exact discrepancy from the loop ranges of the two printers."""
from fractions import Fraction


def counts(v, c, q, m, endpoints):
    rows = 10*m*q + 1
    chains = (v + 3*c)*q
    inner = (v + 3*c)*(q - 1 + 2*endpoints)
    colors = (1 + v + c + inner)*rows*q
    vals = rows*(v + 3*c*q)
    match = chains*rows*rows
    aux = 2*chains*rows*(rows+1)
    root = rows*q
    partners = 2*chains*rows*(rows+2)
    exclusions = 2*chains*rows*rows*(rows-1)
    links = 2*chains*rows*rows*q
    carried = 2*3*c*q*rows*rows
    return colors + vals + match + aux, root + partners + exclusions + links + carried + c*rows


def family(d, k, n, endpoints):
    h = 8*n
    deg = k*h
    q = deg*h
    v = q*q + q*(q+1)
    c = q + q**3 + q*(q+2)
    for _ in range(d):
        v, c = counts(v, c, q, 2**14*deg, endpoints)
    return counts(v, c, k, 2**14*k, endpoints)


checked = 0
for n in range(2, 13):
    for k in range(1, n+1):
        last = Fraction(0)
        for d in range(12):
            v, c = family(d,k,n,False)
            V, C = family(d,k,n,True)
            assert n**(d+1) <= v+c <= V+C <= 2*C <= 3*C <= n**(386*(d+1))
            assert v <= c and V <= C and v < V and c <= C and (c == C) == (d == 0)
            assert Fraction(C, c) > last  # finite check only
            last = Fraction(C, c)
            checked += 1
print(f"Checked both counts for {checked} parameter triples with n=2..12, 1<=k<=n, d=0..11.")
v, c = family(1,1,2,False)
V, C = family(1,1,2,True)
print("At (d,k,n) = (1,1,2) the exact minimum numbers of ordered triples are")
print("paper:", c)
print("Lean: ", C)
print("minimum number of triples present only in the Lean family:", C-c)
# Independent count: exactly two inactive tags per first-stage chain.
# Each additional variable contributes one new chain at the outer lift.
q, m = 256, 2**14 * 16
B = (q*q + q*(q+1)) + 3*(q + q**3 + q*(q+2))
extra = 2*q*(10*m*q+1)*B
K = 10*2**14 + 1
assert C-c == extra*2*K*(K*K+K+2)
assert (C-c)*10**18 < c
print("Cross-check from endpoint variables:", extra, "extra chains in the last lift")
