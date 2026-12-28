"""Enumerate positive rows of the middle arc and flood-fill the actual branch."""
from fractions import Fraction as Q


def pixels(H):
    # Coordinates are in mesh units. This column is the entire star of u.
    points = {(H, y) for y in range(H//64, 7*H//6+1)}
    R = H//2
    # Smaller intervals have height < 1 and are swallowed by the far star.
    while R >= 8:
        slope, offset = Q(3*R, 64*H), -Q(R*R, 32*H)
        for a, b, direction in [(R, 3*R//2, 1), (3*R//2, 2*R, -1)]:
            tilt = Q(direction, 2)
            intercept = Q(R, 8) - tilt*(3*R//2)

            def height(x):
                return max(slope*x + offset, tilt*x + intercept)

            cross = (intercept-offset)/(slope-tilt)
            for i in range(a-1, min(b+1, H)+1):
                # The row supplier has abscissa in (i-1, i+2).
                l, r = max(a, i-1), min(b, i+2)
                if l >= r:
                    continue
                left, right = height(l), height(r)
                inf = min(left, right)
                if l < cross < r:
                    inf = min(inf, height(cross))
                sup = max(left, right)
                attained = (l > i-1 and left == sup) or (r < i+2 and right == sup)
                last = sup//1 - int(sup.denominator == 1 and not attained)
                for j in range(max(1, inf//1), last+1):
                    points.add((i, j))
        R //= 2
    return points


def project(H):
    # Reverse the enumeration. For each row threshold, project the continuous
    # linear pieces into the horizontal direction and add the adjacent corners.
    pixels = {(H, y) for y in range(H//64, 7*H//6+1)}
    R = 8
    while R <= H//2:
        # collect every point where a height crosses an integer on either line
        # or a pixel column changes. Include isolated peaks and open intervals.
        cuts = set(range(R, 2*R+1))
        for y in range(1,1+R//8):
            q=(Q(64*H*y,R)+2*R)/3
            if R < q < 2*R:
                cuts.add(q)
        cuts = sorted(cuts)
        def row(x):
            return max(Q(R*(3*x-2*R),64*H),Q(R,8)-abs(Q(3*R,2)-x)/2)//1
        for a in cuts:
            y=row(a)
            if y > 0:
                for x in range(max(0,a//1-1),min(H,-(-a//1))+1):
                    pixels.add((x, y))
        for a,b in zip(cuts,cuts[1:]):
            z=Q(a+b,2)
            y=row(z)
            if y > 0:
                for x in range(z//1-1,min(H,z//1+1)+1):
                    pixels.add((x, y))
        R *= 2
    return pixels


def check(t):
    H = 16*4**t
    unseen = pixels(H)
    assert unseen == project(H)
    n = len(unseen)
    root = (H, H)
    parts = []
    while unseen:
        seed = root if not parts else next(iter(unseen))
        unseen.remove(seed)
        stack = [seed]
        size = 0
        low = high = seed[0]
        touches = False
        while stack:
            x, y = stack.pop()
            size += 1
            low, high = min(low,x), max(high,x)
            touches |= y == 1
            for p in ((x-1,y), (x,y-1), (x+1,y), (x,y+1)):
                if p in unseen:
                    unseen.remove(p)
                    stack.append(p)
        parts.append((low,high,size,touches))
    assert len(parts) == t+3
    assert parts[0][1] == H and all(p[3] for p in parts)
    assert sum(p[2] for p in parts) == n
    print('mesh 1/'+str(H), 'pixels', n, 'root component', parts[0][2],
          'removed', n-parts[0][2], 'components', len(parts))
    print('column ranges and sizes', sorted(p[:3] for p in parts))


for t in range(2,6):
    check(t)
print("Both enumerations agree point by point on all four grids.")
