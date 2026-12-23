from pathlib import Path
import subprocess as sp
import sys
here=Path(__file__).resolve().parent
src=Path(sys.argv[1]).resolve()
rev='a9d52cd52f439085d5bcb306a8c318cd258878e9'
note='notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/'
def part(f,a,b):
 s=sp.check_output(['git','-C',str(src),'show',rev+':'+note+f+'.lean'],text=True)
 return '\n'.join(s.splitlines()[a-1:b])
def edit(s, replacements):
 for a,b in replacements:
  assert s.count(a)==1, (a,s.count(a))
  s=s.replace(a,b)
 return s
scheme=edit(part('Automata/Scheme',96,111),[
 ('theorem list_repeated','theorem list_repeated_strict'),
 ('.input.entries','.strictInput.entries'),
 ('ConstTime.list_input','ConstTime.list_strict')])
red=edit(part('Automata',111,144),[
 ('reduces_automatonReduction','reduces_strict'),
 ('WordReduces L AutomatonReduction','StrictReduction L'),
 ('(E x).input, fun x => ?correct','(E x).strictInput, fun x => ⟨_,_,rfl,(E x).unique_proper,(E x).unique_keys⟩, fun x => ?correct'),
 ('(E x).input_mem_iff','(E x).strict_mem'),
 ('change (E x).automaton.code.length + 1 ≤ _','change (E x).uniqueDFA.code.length + 1 ≤ _\n    refine Nat.le_trans (Nat.succ_le_succ (E x).short_code) ?_'),
 ('.list_repeated _ _','.list_repeated_strict _ _')])
trans=edit(part('Grandjean',21,31),[
 ('WordReduces.eventuallyEasy','StrictReduction.eventuallyEasy'),
 ('h : WordReduces L L\'','h : StrictReduction L'),
 ('easy : Easy L\'','easy : EasyOnStrict'),
 ('⟨f, reduces,','⟨f, strict, reduces,'),
 ('decides (f x)','decides (f x) (strict x)')])
body=edit((here/'Reduction.lean.in').read_text(),[('@@SCHEME@@',scheme),('@@REDUCTION@@',red),('@@TRANSFER@@',trans)])
print('import RamLinearTime.Automata\n')
for name in ['Validity','Distinct']:
 print((here/(name+'.lean.in')).read_text())
print(body.rstrip())
