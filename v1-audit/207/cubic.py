"""Second check for Note 207. Generate truth tables by XOR of monomials."""
from fractions import Fraction
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
best = []
for n in range(5):
    points = range(1<<n)
    bits = [sum(1 << x for x in points if x & s == s) for s in points if s.bit_count()<=3]
    weight = [sum(1<<x for x in points if x.bit_count()%3==r) for r in range(3)]
    def value(t):
        a,b,c = [m.bit_count()-2*(m&t).bit_count() for m in weight]
        return ((2*a-b-c)**2+3*(b-c)**2)//4
    top,ways,t = -1,0,0
    for i in range(1<<len(bits)):
        if i:
            t ^= bits[(i&-i).bit_length()-1]
        v = value(t)
        if v>top: top,ways=v,1
        elif v==top: ways+=1
    best.append(Fraction(top,4**n))
    print(n,1<<len(bits),ways,best[-1])
assert best==[1,Fraction(3,4),Fraction(9,16),Fraction(31,64),Fraction(121,256)]
assert (4*best[4]/best[3]-2)**2>3 and 4*best[4]/best[3]-2>0
print("Exact squared ratios",best[2]/best[1],best[4]/best[3])
