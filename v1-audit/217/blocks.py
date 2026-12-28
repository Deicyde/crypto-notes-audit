"""An essential full cover whose largest two quotients miss all first-direction edges."""
from fractions import Fraction as F
from itertools import product
from math import prod

V = list(product((0, 1), repeat=3))
forms = [(13*(1-2*x)+12*(z-y), 1+4*x-6*y, 5-4*x-6*z) for x,y,z in V]
assert all(all(row) for row in forms)
for j,row in enumerate(forms):
    for i in range(3):
        other = forms[j ^ (4 >> i)]
        assert [g for g in range(3) if row[g]*other[g] < 0] == [i]


def norm(p):
    return sum(v*v for v in p)


def influence(p):
    return F(sum((v-p[j^4])**2 for j,v in enumerate(p)),norm(p))


def weight(k):
    return prod(F(2**max(0,t-1),256) for t in k)


def test(k):
    p = [prod(v**t for v,t in zip(row,k)) for row in forms]
    Q = [[p[j]//row[g] for j,row in enumerate(forms)] for g in range(3)]
    score = [F((forms[0][g]-forms[4][g])**2*norm(q),norm(p)) for g,q in enumerate(Q)]
    g = score.index(max(score))
    source, partner, actual = influence(p), influence(Q[g]), influence(Q[0])
    M = score[g]
    assert 2 <= source + M*actual/8
    assert 3*M <= 2*M*partner+16
    assert 3 <= 3*source/2+2*partner+actual
    if k[0] == k[1] == k[2] and k[0] % 2 == 0 and k[0] >= 4:
        j = k[0]
        r = F(5,13)**(2*j)
        assert score == [(4+r*F(26**2,2)*(1+F(1,625)))/(1+r), F(208,25), F(208,25)]
        assert score[0] < 8 and g == 1
        assert source == 0 and partner == F(16,13)
    return source, g, score


total = 0
full = 0
count = 0
targets = set()
for k in product(range(1,9),repeat=3):
    source,g,score = test(k)
    target = tuple(t-int(i==g) for i,t in enumerate(k))
    assert target not in targets
    targets.add(target)
    total += weight(k)
    if source == 0 and score[0] < 8 <= max(score):
        full += weight(k)
        count += 1
        assert g != 0
        print('Hidden and every exceptional choice misses the cut:',k,'mass',weight(k))
assert total == F(255,256)**3 and len(targets)==512
assert full >= F(1,8)
print('Positive draws:',len(targets),'probability',total)
print('Hidden with no exceptional cutter:',count,'probability',full)
for j in range(4,129,2):
    test((j,j,j))
print('Even powers 4 to 128 passed')
