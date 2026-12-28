"""Exact products for the original rational and numerator alphabets, in action order."""
from fractions import Fraction as Q
from math import gcd, isqrt, lcm, prod
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")

# Two nonhalting states suffice for all the test programs. There are at
# most 42 formal vertices including Y vertices of unused potential rules.
primes = (659, 661, 673, 677)
assert len(set(primes)) == 4
assert all(p > 16*41+1 and all(p % d for d in range(2, isqrt(p)+1)) for p in primes)
P = prod(primes)
A = P**8
B = prod(p**(8*j) for j, p in enumerate(primes, 1))
C = A**7 // B
assert C*B == A**7
I = (1, 0, 0, 1)
steps = {"inc1": (1, 2, {1: 2}), "inc2": (1, 3, {1: 3}),
         "dec1": (2, 5, {2: 5}), "dec2": (3, 5, {3: 5}),
         "zero1": (2, 10, {1: 5}), "zero2": (3, 15, {1: 5, 2: 10})}


def mul(L, R):
    a, b, c, d = L
    e, f, g, h = R
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def scale(k, L):
    return tuple(k*entry for entry in L)


def U(s):
    return 1-16*s, 16*s, -16*s, 1+16*s


def kappa(i):
    return 2**(3-i) * P**(4+i)


def mu(dx, dy):
    return prod(Q(p)**(8*(dx+j*dy)) for j, p in enumerate(primes, 1))


def clear(L):
    d = lcm(*(x.denominator for x in L))
    return tuple(int(d*x) for x in L), d


@lru_cache(None)
def letter(s, t, i, j, dx, dy, mark):
    a, b = Q(kappa(j), kappa(i))*mu(dx, dy), kappa(j)*mark
    mat = mul(U(t), mul((a, b, 0, 1), U(-s)))
    return a, b, *clear(mat)


def run(n, program, extra):
    # X vertices 1, 2, 3 (halt), Y vertices 5, 6. The other
    # branches of test instructions are irrelevant to this particular run.
    N = 2**n
    height = N
    peaks = []
    letters = []
    state = 1
    phase = 0

    def add(end, step, mark=0, switch=False):
        nonlocal phase, state
        letters.append((state, end, phase, phase+int(switch), *step, mark))
        state, phase = end, phase+int(switch)

    assert 1 <= len(program) <= 2
    for k, op in enumerate(program):
        peaks.append(height)
        for _ in range(height-1):
            add(state, (7, -1))
        add(5+k, (7, -1), 16)
        step, dy, exits = steps[op]
        loops, rem = divmod(7*height-1, step)
        assert rem+1 in exits
        for _ in range(loops):
            add(state, (-step, dy))
        add(2 if k+1 < len(program) else 3, (-rem-1, exits[rem+1]), 16)
        height = loops*dy + exits[rem+1]
    H, F = peaks[-1], height
    add(7, (0, 1), switch=True)
    for y in range(F, -1, -1):
        add(7, (0, -1), -16 if y in peaks+[F] else 0)
    at_origin = len(letters)
    add(8, (0, 0), switch=True)
    for x in range(1, 7*H+extra+1):
        add(8, (1, 0), -16 if x in [7*h for h in peaks] else 0)
    add(9, (0, 0), switch=True)
    for _ in range(7*(H-N)+extra):
        add(9, (-1, 0))

    # One pass multiplies the wrapped integer matrices without normalizing.
    # A second representation uses reduced rational affine coefficients.
    reg = Q(17*kappa(0))
    mult, bias = Q(1), Q(0)
    weight, product = 1, I
    peak_reg = peak_mat = common = 1
    D = P**(56*H-5)
    for idx, edge in enumerate(letters, 1):
        a, b, mat, d = letter(*edge)
        product, weight = mul(mat, product), weight*d
        reg = a*reg + b
        mult, bias = a*mult, a*bias+b
        den = lcm(mult.denominator, bias.denominator)
        peak_reg, peak_mat = max(peak_reg, reg.denominator), max(peak_mat, den)
        common = lcm(common, den)
        if idx == at_origin:
            expected = Q(1, B**N) + sum(Q(16, A**(7*h)) for h in peaks)
            assert reg == kappa(1)*expected and reg.denominator == D
            assert den == 2*D == weight//gcd(weight, *product)
            assert mul(U(-7), mul(product, U(1))) == scale(weight, (mult, bias, 0, 1))
        else:
            assert reg.denominator < D and den < 2*D
    assert reg*mu(-7*N, N) == kappa(3)
    assert (peak_reg, peak_mat, common) == (D, 2*D, 8*D)
    # Construct T from the actual first, last and diagonal factors.
    f = (kappa(0)*17)
    last_inverse = (C**N, kappa(3)*C**N, 0, 1)
    first_inverse = (Q(1, B**N), Q(-f, B**N), 0, 1)
    diag = (Q(kappa(3)*B**N, kappa(0)), 0, 0, 1)
    target = mul(U(9), mul(last_inverse, mul(diag, mul(first_inverse, U(-1)))))
    num, d = clear(target)
    assert d == 8
    scalar = B**(F+1) * A**(7*(H-N)+extra)
    assert weight == 8*scalar
    assert product == scale(scalar, num)
    if n == 0 and program == ["inc1"] and not extra:
        assert len(letters) == 33
    return len(letters), D.bit_length(), scalar.bit_length()


programs = [(0, ["inc1"]), (0, ["inc2"]), (1, ["dec1"]), (0, ["zero1"]),
            (0, ["zero2"]), (1, ["zero2"]), (0, ["inc2", "dec2"])]
for n, ops in programs:
    for extra in (0, 3):
        print(n, ",".join(ops), "extra", extra, "edges / D bits / scalar bits", *run(n, ops, extra))
print("Verified all 6 operation types, both zero2 exits, 14 complete paths.")
