"""Assemble the exact pinned declarations needed for the audit."""
from pathlib import Path
import subprocess
import sys

src = Path(sys.argv[1]).resolve()
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
if subprocess.check_output(['git','-C',str(src),'rev-parse','HEAD'],text=True).strip() != pin:
    sys.exit('Wrong upstream revision')
note = 'notes/000205-three-query-lcc-bound/lean/ThreeQueryLCC/'
shared = 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/'
subprocess.run(['git','-C',str(src),'diff','--quiet',pin,'--',note,shared,
                'notes/000205-three-query-lcc-bound/tex'],check=True)

def take(f, start, stop):
    lines=(src/(f+'.lean')).read_text().splitlines()
    print('\n'.join(lines[start-1:stop]))

def transfer():
    print('namespace LinearCode\nvariable {F ι : Type} [Field F]')
    take(shared+'Algebra/Codes/Basic',90,91)
    print('end LinearCode')
    take(note+'Linear/NormalForm',11,76)
    print('end ThreeQueryLCC')
    print(Path(__file__).with_name('Budget.lean').read_text())

print('import Shared.LinearAlgebra.Logb')
print('''import Shared.Probability.Uniform
import Shared.Probability.Measure.Definitions
import Shared.Algebra.Codes.Defs
import Shared.LinearAlgebra.Subspaces
import Shared.Cryptography.Definitions.Queries
''')
take(shared+'Cryptography/Definitions/Transcripts',5,16)
print('end')
take(shared+'Cryptography/Ideal/Basic',9,185)
print('end')
take(shared+'Probability/Measure/Distance',11,16)
take(shared+'Probability/Measure/Distance',122,143)
print('end')
take(note+'Definitions',18,53)
print('end\nnamespace ThreeQueryLCC\nopen Fintype (card)')
take(note+'Statements',29,41)
print('end ThreeQueryLCC')
take(note+'Linear/RecoverySets',15,126)
print('end ThreeQueryLCC')
take(note+'Coins',15,93)
print('end ThreeQueryLCC')

for name in ('Pairs', 'Correct', 'Ceiling'):
    lines=Path(__file__).with_name(name+'.lean').read_text().splitlines()
    print('\n'.join(line for line in lines if not line.startswith('import ')))
    print('end')
transfer()
