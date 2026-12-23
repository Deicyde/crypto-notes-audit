"""All degree pairs at the first noncommutative trace level."""
from firstlayer import dim


def low(s,t):
    return (s+1)*(t+1)*(s+t+2)//2


def high(p,s,t):
    return p*p*(s+t+2-p)+low(p-2-s,p-2-t)


count = 0
for p in (2,3,5,7):
    diagonal = []
    for s in range(p):
        for t in range(p):
            rank_deficit = dim(p,s,t)
            if s+t <= p-2:
                assert rank_deficit == low(s,t)
            if s+t >= p-2:
                assert rank_deficit == high(p,s,t)
            if s==t:
                diagonal.append(rank_deficit)
            count += 1
    print(f"p={p}: all {p*p} pairs checked, diagonal dimensions {diagonal}")
assert count == 87
print(f"{count} independent point-value systems matched.")
