"""Rational margins and an exhaustive small-cube check. Python 3.10+."""
from collections import Counter
from fractions import Fraction as F


def angular_bounds():
    # Machin's identity. (5+i)^4 times (239-i) has argument pi/4.
    a, b = 1, 0
    for _ in range(4):
        a, b = 5*a-b, a+5*b
    assert 239*a+b == 239*b-a > 0
    pi_lower = 16*sum(F((-1)**k, (2*k+1)*5**(2*k+1)) for k in range(4)) - F(4,239)
    t = F(1047, 1000)
    assert 3*t < pi_lower
    print(f'pi lower bound {pi_lower}, margin over 3t = {pi_lower-3*t}')
    for d, target in ((2, F(100,1003)), (3, F(25,208))):
        x = t/(2*d)
        y = 3*x
        assert 0 < x < y < 1
        cos_upper = 1-x*x/2+x**4/24
        cos_lower = 1-y*y/2+y**4/24-y**6/720
        assert 0 < cos_upper < 1 and cos_lower > 0
        lower = d*d*(1/cos_upper-1)*cos_lower
        assert lower > target
        print(f'd={d}: d^2 * rate lower bound exceeds {target} by {lower-target}')
    # sec x - 1 >= x^2/2 since (1+x^2/2)(1-x^2/2+x^4/24)
    # equals 1+x^4*(x^2-10)/48.
    lower = t*t/8*(1-F(1,2)*(3*t/8)**2)
    assert lower > F(1,8) > F(25,208)
    print(f'd>=4: d^2 * rate lower bound exceeds 1/8 by {lower-F(1,8)}')
    # Independent quadratic scalar bound at radius 1/25.
    assert (1+F(1,25))**2 <= 2 and F(1,25) > F(25,208*4)
    interpolated = F(23,25)*F(1,2) + F(2,25)*3*F(3,2)**2
    assert interpolated == 1
    print(f'quadratic odd-characteristic bound at 1/25: {interpolated}')


def circuit_bounds():
    assert 2**5 < 4*4**2 <= 2**6 and 2**6 < 4*5**2 <= 2**7
    assert 6 <= F(16,5)*2 and 7 <= F(16,5)*F(9,4)
    assert 6**2 >= 2**5 and 2 + 3/F(5,2) <= F(16,5)
    for p, log_lower, factor in [(3,F(30,19),F(2,3)), (5,F(9,4),F(4,5)), (7,F(11,4),1)]:
        assert p**log_lower.denominator > 2**log_lower.numerator
        assert factor*(3/log_lower + F(1,2)) <= F(8,5)
    assert 39*F(8,5)**2 < 100
    print('circuit factor: 39*(8/5)^2 =', 39*F(8,5)**2, '< 100')


def transform(v, walsh):
    # Integer Walsh sums or multilinear coefficients on the Boolean cube.
    out = list(v)
    step = 1
    while step < len(out):
        for j in range(len(out)):
            if j & step:
                a, b = out[j-step], out[j]
                out[j-step], out[j] = (a+b, a-b) if walsh else (a, b-a)
        step *= 2
    return out


def cubes(n):
    size = 1 << n
    high = [j for j in range(size) if j.bit_count() > 2]
    weights = [25**(n-j.bit_count()) for j in range(size)]
    denom = size * 25**n
    counts, maxima = Counter(), Counter()
    # All nonconstant Boolean functions, including both complements.
    for mask in range(1, (1 << size)-1):
        values = [mask >> i & 1 for i in range(size)]
        coeff = transform(values, False)
        degree2 = {p for p in (2,3,5,7) if all(coeff[i] % p == 0 for i in high)}
        real = all(coeff[i] == 0 for i in high)
        assert real == (5 in degree2) == (7 in degree2)
        if not degree2:
            continue
        assert size <= 4*min(sum(values), size-sum(values))
        spectrum = transform([1-2*x for x in values], True)
        numerator = sum(w*abs(t) for w,t in zip(weights, spectrum))
        assert numerator <= denom
        if 2 in degree2:
            assert len({abs(t) for t in spectrum if t}) == 1
        if 3 in degree2 and not real:
            counts['mod3-only-vs-real'] += 1
        for p in degree2:
            counts[p] += 1
            maxima[p] = max(maxima[p], numerator)
    print(f'n={n} nonconstant degree <= 2 counts (F2, F3, real):',
          (counts[2],counts[3],counts[5]), 'F3 but not real:', counts['mod3-only-vs-real'])
    print('  exact maximum norms at 1/25:',
          ', '.join(str(F(maxima[p],denom)) for p in (2,3,5)))


if __name__ == '__main__':
    angular_bounds()
    circuit_bounds()
    for n in range(1, 5):
        cubes(n)
