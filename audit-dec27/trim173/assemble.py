"""Build one replay unit from the checked modules, preserving declaration order."""
from pathlib import Path
import re

base = Path(__file__).resolve().parent
names = 'Maps Functor Trim Iterate Size LK Frege Resolution Retract Transfer Filter Count Distinct Gap Sharp Budget Bounds'.split()
imports = []
parts = []
for name in names:
    lines = (base / (name + '.lean')).read_text().splitlines(keepends=True)
    while lines and lines[0].startswith('import '):
        dep = lines.pop(0).strip().split()[1]
        if dep in names:
            assert names.index(dep) < names.index(name)
        else:
            assert dep.startswith(('DepthHierarchy.', 'Shared.', 'Mathlib.'))
            if dep not in imports:
                imports.append(dep)
    body = ''.join(lines)
    assert not re.search(r'^\s*(?:import |#eval|set_option)|\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|extern|implemented_by|partial)\b', body, re.M), name
    parts.append('-- ' + name + '.lean\n' + body.rstrip() + '\n')
print(''.join('import ' + dep + '\n' for dep in imports))
print('\n'.join(parts), end='')
