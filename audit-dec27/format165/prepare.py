"""Replay the prior audit with exactly three proof-lint edits and no changes to declarations."""
import hashlib, sys
from pathlib import Path
data=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(data).hexdigest()=='764b34e40a03cb00006a58de4e2324fe4325a5d7a77c73f6721f425619a55049'
s=data.decode().splitlines()
for i,old,new in [
    (100,'simp [specific, newKey] <;> omega','simp [specific, newKey]; omega'),
    (232,'Equations.uniqueDFA,Equations.automaton,','Equations.uniqueDFA,'),
    (274,'[scheme, List.length_cons,','[List.length_cons,')]:
    assert s[i-1].count(old)==1
    s[i-1]=s[i-1].replace(old,new)
print('\n'.join(s))
