"""Reuse the earlier two-deadline lemma and add the comparison on one source."""
from pathlib import Path
from hashlib import sha256
import sys
root=Path(__file__).resolve().parent
p=Path(sys.argv[1]).read_bytes()
assert sha256(p).hexdigest()=='46ae22bd24e001f7cb0db1ecaf55f61dff2b6af18bba32146d75aa744efaaf3e'
lines=p.decode().splitlines()
assert lines[122]=='end Library' and lines[202].startswith('def sample') and lines[209].startswith('   h sample 256')
print('\n'.join(lines[:4]+[lines[11]]+lines[16:123]+lines[201:210]+['end RamLinearTime.Clock165']))
for f in ['Slow.lean','Fast.lean','Compare.lean']:
    print((root/f).read_text())
