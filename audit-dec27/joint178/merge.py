"""Load the earlier partial-trial compiler over the same oracles."""
import re
from pathlib import Path
base=Path(__file__).resolve().parent.parent/'guess178'
print('import Choice178')
print('import Shared.Complexity.Machines.Time')
print('import Shared.Complexity.PolyTime.Calculus.MoreNumbers')
seen={'Shared.Complexity.Machines.Time','Shared.Complexity.PolyTime.Calculus.MoreNumbers','GraphIsomorphism.Oracles.Recursion'}
for name in ['Guard','Budget','Joint']:
    s=(base/(name+'.lean')).read_text()
    lines=s.splitlines(keepends=True)
    while lines and lines[0].startswith("import "):
        assert lines.pop(0).strip().split()[1] in seen
    s=''.join(lines)
    assert not re.search(r"^\s*(?:import |#eval|set_option)|\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|extern|implemented_by|partial\s+def)\b",s,re.M),name
    assert s.count('noncomputable section')==1
    print('\n-- '+name+'.lean\n'+s.rstrip()+'\nend')
    seen.add(name)
