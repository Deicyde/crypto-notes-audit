"""Rational inequalities in Normalization.md. Pure Python, no heavy computations."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")


def series(x,n):
    total = term = F(1)
    for i in range(1,n+1):
        term *= x/i
        total += term
    return total


def floor_exp_minus(x):
    # Taylor's theorem with negative argument, odd truncation below the function.
    assert x >= 0
    return series(-x,151)


def lower(x):
    assert 0 <= x <= 64
    return (1-x/64)**64


def main():
    kappa = 1 - F(2,10**9)
    # Classical elementary bounds 333/106 < pi < 22/7.
    pi_low, pi_high = F(333,106), F(22,7)
    rmax = F(8183,9)+64
    assert rmax < 974
    theta = F(98,10**11)
    assert series(2*pi_low**2*1024/974,80)*theta>1
    q = kappa*(1+2*theta/(1-theta))
    assert q**3 < 1-F(11,10**11)
    print("For exact input masses the printed next-tail upper limit is < (1 - 1.1e-10) of the true tail.")
    assert 1 < F(58-1,32)**2/pi_high
    missed_low = 2*sum(floor_exp_minus(F((354+2*j)**2,4096)) for j in range(10))/58
    assert missed_low > F(55,10**16)
    print("Uniform omitted pin fraction > 5.5e-15 by the two tails of the difference coordinate.")

    assert 90**2 < F(4087,8192)*128**2 < 91**2
    assert 1 < (7-1)**2 * F(4105,9*4096)/pi_high
    assert 1 < (5-1)**2 * F(2,9)/pi_high
    assert 1 < (59-1)**2 * F(4,4105)/pi_high
    assert 4*177**2 > F(61,2)*4105
    assert series(F(61,2),90)*F(6,10**14) > 1
    assert series(F(4*355,4105),6)*F(71,100)>1
    assert F(2*86**2,9)>140 and series(F(140),140)>10**60
    assert series(F(2*(2*86+1),9),2)>2
    missing = 4*F(6,10**14)/(1-F(71,100))*7*5 + 4*F(1,10**60)*7*59
    assert missing < F(29,10**12)
    # On this central box the pin threshold is at most -39/8 in standard units.
    assert (84-7-F(115,2))/4 == F(39,8)
    assert series(F(39,8)**2/2,4) > 100
    y_weight = sum(lower(F(2,9)*max((y-90)**2,(y-91)**2)) for y in range(84,97))
    pair_weight = sum(lower(F(u*u,9))*sum(lower(F(v*v,4096))
                      for v in range(-90,91) if (u-v)%2==0) for u in range(-7,8))
    denominator = F(99,100)*y_weight*pair_weight
    assert denominator > 770
    assert missing/denominator < F(38,10**15)
    print("At (0,128) the normalized denominator exceeds 770, omitted weight < 2.9e-11.")
    print("Omitted pin fraction there < 3.8e-14.")
    d_low, d_high = F(10000025,10**16),F(100002,10**14)
    assert (1-d_low)**2 > kappa*(1-F(55,10**16))
    assert (1-d_high)**2 < kappa*(1-F(38,10**15))
    print("Sharp relative deficit threshold is between 1.0000025e-9 and 1.00002e-9.")


if __name__=="__main__":
    main()
