"""Re-elaborate the argument for Theorem 1.1 without importing Theorem 1.3's proof."""
import re, subprocess, sys
from pathlib import Path
pin='a9d52cd52f439085d5bcb306a8c318cd258878e9'
path='notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation.lean'
src=Path(sys.argv[1]).resolve()
here=Path(__file__).resolve().parent
assert subprocess.check_output(['git','-C',src,'rev-parse','HEAD'],text=True).strip()==pin
data=subprocess.check_output(['git','-C',src,'show',pin+':'+path],text=True).splitlines()
assert data[0]=='import RamLinearTime.Speedup'
assert data[30]=='section' and data[89].startswith('  have lower ') and data[92].endswith(' := speedup U d')
assert 'certifies q.1' in data[114] and data[163].endswith('easy.eventuallyEasy⟩')
data[0]='import RamLinearTime.Statements'
data[30]=(here/'Clock.lean').read_text()+'\n\nsection'
data[85]=data[85].replace('subquadratic (U','subquadratic (clock : OneClock) (U')
data[90]=''
data[92]=data[92].replace('speedup U d','clock U K₀')
data[114]=data[114].replace('(certifies q.1 _ (lower _) (upper _).le).2','certifies q.1')
data[133]=data[133].replace('exists_hard :','exists_hard (clock : OneClock) :')
data[136]=data[136].replace('subquadratic easy U','subquadratic easy clock U')
data[161]=data[161].replace('separation :','separation_from_clock (clock : OneClock) :')
data[162]=data[162].replace(':= exists_hard',':= exists_hard clock')
body='\n'.join(data[:164])
assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|set_option|extern|implemented_by|speedup U)\b',body)

# Check the local module closure separately from the application of the
# two actual speedup theorems in Full.lean. Mathlib is external.
def dependencies(body):
    found=set()
    roots={'RamLinearTime':src/'notes/000165-ram-nondeterministic-linear-time/lean',
           'Shared':src/'notes/000017-index-of-encryption-and-complexity-notes/lean/shared'}
    def walk(text):
        for line in text.splitlines():
            m=re.match(r'^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_.]+)',line)
            if m is None: continue
            module=m[1]
            prefix=module.split('.')[0]
            if prefix=='Mathlib' or module in found: continue
            if prefix not in roots:
                raise ValueError(('unknown dependency',module))
            found.add(module)
            file=roots[prefix]/(module.replace('.','/')+'.lean')
            walk(file.read_text())
    walk(body)
    return found

used=dependencies(body)
assert len(used)==47 and len([m for m in used if m.startswith('RamLinearTime.')])==20
assert 'RamLinearTime.Separation' not in used
assert not any(m.startswith(('RamLinearTime.Speedup','RamLinearTime.InMemory.Speedup')) for m in used)

print(body)
print("""
theorem downstream (h : Speedup) : Separation :=
  separation_from_clock (oneClock_of_speedup h)

#print axioms oneClock_of_speedup
#print axioms remove_forall
#print axioms remove_exists
#print axioms subquadratic
#print axioms exists_hard
#print axioms separation_from_clock
#print axioms downstream
end RamLinearTime""")
