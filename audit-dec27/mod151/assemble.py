"""Put the comparisons in dependency order, preserving the declarations."""
import re
from pathlib import Path
here=Path(__file__).resolve().parent
seen={'Majority.Background.FormulaSize','Majority.Statements.Formulas','Bound151'}
print('import Bound151')
for name in 'Signs Layers Halves Upper Asymptotic AllLengths Cutoff Fraction Window Applied'.split():
    lines=(here/(name+'.lean')).read_text().splitlines(keepends=True)
    while lines and lines[0].startswith('import '):
        dep=lines.pop(0).split()[1]
        assert dep in seen,(name,dep)
    body=''.join(lines)
    assert not re.search(r'^\s*(?:import |#eval|set_option)|\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|extern|implemented_by|partial\s+def)\b',body,re.M),name
    print('\n-- '+name+'.lean\nsection\n'+body.rstrip()+'\nend')
    seen.add(name)
