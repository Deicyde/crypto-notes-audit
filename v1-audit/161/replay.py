"""Combine the pinned cost definitions with our independent arithmetic proof."""
from pathlib import Path
from subprocess import check_output
import sys
pin = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
path = 'notes/000161-shallow-functions-sums-of-products/lean/SumsOfProducts/'
def read(name):
    return check_output(['git','-C',sys.argv[1],'show',pin+':'+path+name+'.lean']).decode().splitlines()
print('import Std\nset_option autoImplicit false\nnotation "ℕ" => Nat\nnamespace CheckCost')
for name, ids in [('Degrees/Phases',[22,25]),('Blocks/Parameters',[23,26,29,32,41,44,47])]:
    lines=read(name)
    for i in ids:
        assert lines[i-1].startswith('def ')
        print(lines[i-1])
source=read('Blocks')[64]
assert source.strip().endswith(' ≤ ℓ ^ C :=')
print('def cost (ℓ : ℕ) : ℕ := '+source.strip().split(' ≤ ')[0])
print(Path(__file__).with_name('Cost.lean').read_text())
