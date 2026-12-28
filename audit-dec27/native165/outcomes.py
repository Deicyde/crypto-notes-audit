"""Trace both weaker verifier hypotheses to the paper's remaining claims."""
import contextlib, io, runpy, sys
from pathlib import Path

here=Path(__file__).resolve().parent
buffer=io.StringIO()
with contextlib.redirect_stdout(buffer):
    helpers=runpy.run_path(str(here/'consequence.py'))
down=buffer.getvalue()
pin, path, src, git=(helpers[k] for k in ('pin','path','src','subprocess'))
def version(name):
    return git.check_output(['git','-C',src,'show',pin+':'+str(Path(path).with_name(name+'.lean'))],text=True)

sep,g,a=map(version,['Separation','Grandjean','Automata'])
assert g.startswith('import RamLinearTime.Separation\n')
assert a.splitlines()[2]=='import RamLinearTime.Grandjean'
imports='\n'.join(g.splitlines()[1:3]+a.splitlines()[:2])
closure=helpers['dependencies'](down+'\n'+imports)
assert not closure.intersection({'RamLinearTime.Separation','RamLinearTime.Grandjean','RamLinearTime.Automata'})
assert not any(m.startswith(('RamLinearTime.Speedup','RamLinearTime.InMemory.Speedup')) for m in closure)
assert len(closure)==67 and sum(m.startswith('RamLinearTime.') for m in closure)==40
print('import Alternative')
print('import Rounded')
print(imports)
print("""
namespace RamLinearTime
open Complexity.WordRAM Filter

def HardWitness : Prop := ∃ L ∈ NTIME fun n => n, ¬ EventuallyEasy L

theorem HardWitness.separates (h : HardWitness) : Separation :=
  let ⟨_,mem,hard⟩ := h
  ⟨_,mem,fun easy => hard easy.eventuallyEasy⟩
""")
tail=sep[sep.index('/-- **Theorem 1.1, spelled out.'):].replace(':= separation\n',':= h.separates\n')
body=tail+'\n'+g[g.index('namespace RamLinearTime'):]+'\n'+a[a.index('namespace RamLinearTime'):]
for theorem in ['worstCase','linearTime','grandjeanSeparation','naturalProblem']:
    old='theorem '+theorem+' :'
    assert body.count(old)==1
    body=body.replace(old,old[:-1]+'(h : HardWitness) :')
assert body.count(':= exists_hard')==3
print(body.replace(':= exists_hard',':= h').rstrip())
print("""
namespace RamLinearTime

def Conclusions : Prop :=
  Separation ∧ WorstCase ∧ LinearTime ∧ GrandjeanSeparation ∧ NaturalProblem

theorem HardWitness.results (h : HardWitness) : Conclusions :=
  ⟨h.separates, worstCase h, linearTime h, grandjeanSeparation h, naturalProblem h⟩

theorem hard_from_alternative (h : Effect.Alternative) : HardWitness := by
  apply exists_hard
  intro U a
  obtain ⟨V,C,K,ok⟩ := h U a
  exact ⟨V,C,K,fun x => (ok x).1⟩

theorem powers_results (h : Rounded.Powers) : Conclusions :=
  HardWitness.results (Rounded.power_hard h)

theorem silent_results (h : Effect.Alternative) : Conclusions :=
  (hard_from_alternative h).results

#print axioms worstCase
#print axioms linearTime
#print axioms grandjeanSeparation
#print axioms naturalProblem
#print axioms reduces_automatonReduction
#print axioms HardWitness.results
#print axioms powers_results
#print axioms silent_results
end RamLinearTime""")
