"""Check the rule totals and exact boundary lengths using integer arithmetic."""
from math import comb, isqrt
from pathlib import Path
import re
from subprocess import check_output
import sys

if not __debug__:
    raise ValueError("Run Python with assertions enabled")
pin = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
source = Path(sys.argv[1])
root = "notes/000170-frege-mod-p-pigeonhole/"
shared = "notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/ProofSystems/Frege/"
lean = root + "lean/FregeModP/"


def read(path):
    return check_output(["git", "-C", source, "show", f"{pin}:{path}"]).decode()


def symbols(text):
    # All five core rules and the selected defining rules use this fragment.
    counts = []
    for rule in text.split("rule ")[1:]:
        tokens = re.findall(r"∼|⋎|\.and|const (?:true|false)|[pqr]|[^\[\]() ,\s]", rule)
        assert all(token in {"∼", "⋎", ".and", "const true", "const false", "p", "q", "r"}
                   for token in tokens), tokens
        counts.append(len(tokens))
    return counts


rules = read(shared + "Shoenfield.lean").splitlines()
convert = read(lean + "Background/OrdinaryFrege.lean")
assert "[.const false, .const true, .not, .or, .and]" in convert
assert "| .not | .or => []" in rules[31]
assert "Shoenfield.core ++ basis.flatMap Shoenfield.defining" in rules[40]
sizes = symbols(rules[27]) + symbols(rules[33]) + symbols(rules[32]) + symbols(rules[34])
assert sizes == [4, 4, 4, 10, 10, 2, 1, 6, 6, 9]
assert "(F.map Rule.size).sum + 23" in read(lean + "SmallRank/Lines.lean")
assert "6 * F.ruleSize + 6" in read(lean + "SmallRank.lean")
assert "Let $C=R+8$" in read(root + "tex/rank.tex")
paper = max(23, *sizes) + 8
single, duplicate = (6*(23 + copies*sum(sizes)) + 6 for copies in (1, 2))
assert (paper, single, duplicate) == (31, 480, 816)
print("Shoenfield rule sizes:", *sizes, "total", sum(sizes))
print("Paper, single list, doubled list:", paper, single, duplicate)


def level(s):
    return (7*4**s)**6


def cost(n, functional, copies):
    length = (n+1)*(2*n-1) + 5*copies*(n*comb(n+1,2) + functional*(n+1)*comb(n,2))
    return 4*n*length**2


def largest_t(L,s):
    t = isqrt(isqrt((2**s-1)//L))
    assert L*t**4 < 2**s <= L*(t+1)**4
    return t


def wins(L,s,n,f,v):
    return level(s) <= n and cost(n,f,v) < 2**largest_t(L,s)


for C,j1,j2 in [(1,49,50),(paper,54,55),(single,59,60),(duplicate,59,61)]:
    for c,j in [(1,j1),(2,j2)]:
        L = C*c
        for f in (0,1):
            for v in (1,2):
                # At a fixed level, n increases the input cost strictly.
                first = next(i for i in range(1,j+1) if wins(L,i,level(i),f,v))
                assert first == j
        print(f"C={C} c={c} first s={j} largest t={largest_t(L,j)}")
assert 2**600 < level(49)
assert level(50) == 4096 * level(49)
assert level(61) == 2**24 * level(59)
assert largest_t(duplicate,59) == 5155

for f in (0,1):
    for v in (1,2):
        low, high = level(59), level(60)-1
        assert low < 2**736 < high
        assert wins(duplicate,59,low,f,v)
        assert not wins(duplicate,59,2**736,f,v)
        assert wins(duplicate,60,level(60),f,v)
        while high-low > 1:
            mid = (low+high)//2
            if wins(duplicate,59,mid,f,v):
                low = mid
            else:
                high = mid
        assert cost(low,f,v) < 2**5155 <= cost(low+1,f,v)
        print(f"{'FPHP' if f else 'PHP'} v={v} final success in level 59: {low}")
