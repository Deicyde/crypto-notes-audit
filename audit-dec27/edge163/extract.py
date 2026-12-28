"""Take the machine definitions verbatim at the audited commit."""
from pathlib import Path
from hashlib import sha256
from subprocess import check_output
from sys import argv

pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
base = 'notes/000163-sat-time-space-lower-bound/lean/SatTimeSpace/Definitions/'
lib = 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/'
def show(path, first, last):
    raw = check_output(['git', '-C', argv[1], 'show', pin + ':' + path + '.lean'])
    print('\n'.join(raw.decode().splitlines()[first-1:last]))

print('''import Std
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Support
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Shared''')
show(lib+'LinearAlgebra/Definitions/Growth',15,16)
print('end Shared')
show(base+'RAM',5,113)
print('namespace SatTimeSpace')
show(base+'OtherModels',130,136)
print('end SatTimeSpace')
here = Path(__file__).resolve().parent
root = Path(argv[2]) if len(argv) > 2 else here.parent.parent
rate = (root/'v1-audit/163/Rate.lean').read_text()
if sha256(rate.encode()).hexdigest() != 'd04dd5473c0944970aaacf271d9f1d329d3459845207c72c818dc65af969ea04':
    raise ValueError('Unexpected v1-audit/163/Rate.lean')
print(rate.split('theorem charged',1)[0].replace('open Shared Filter','open Shared'))
print('end SatTimeSpace.Rate')
text = (root/'audit-dec27/word163/Normalize.lean').read_text()
if sha256(text.encode()).hexdigest() != '770bb2cc0cfb65ec85092f2906319d227fdec00e1c8ebf00aaf1aa28d78eccc9':
    raise ValueError('Unexpected audit-dec27/word163/Normalize.lean')
print('namespace SatTimeSpace.WidthAudit\nopen RAM')
print(text[text.index('def query'):text.index('theorem transfer')])
print('end SatTimeSpace.WidthAudit')
