"""Combine the 13 audit modules under the original Mathlib-based definitions."""
from pathlib import Path
import re

base=Path(__file__).resolve().parent
src=base.parent/'repair165'
names='Words Interface Start Costs InPlace Separate MemoryPrefix LibraryPrefix MemoryResult LibraryResult Repair Readback Witness'.split()
print((base/'Native.lean').read_text())
for name in names:
    data=(src/(name+'.lean')).read_text()
    body=re.sub(r'^import [^\n]+\n','',data,flags=re.M)
    body=body.replace('simp only [iterate165,','simp only [it_zero,it_succ,')
    body=body.replace('Program.runOn, iterate165,','Program.runOn, Nat.iterate,')
    body=body.replace('iterate165,','it_succ,')
    if name=='InPlace':
        body=body.replace('Function.update,','update_eq_165,')
        body=body.replace('Config.assign, addr]','Config.assign, update_eq_165, addr]')
        body=body.replace('    exact a\n  | op', '    simp only [pair, Instr.exec, Config.assign, update_eq_165]\n    exact a\n  | op')
        body=body.replace('simp only [Instr.exec, r.dry, List.headD_nil]', 'simp only [pair, Instr.exec, Config.assign, update_eq_165, r.dry, List.headD_nil]')
    print('\n-- '+name+'.lean\nsection\n'+body.rstrip()+'\nend')
print((base/'Contracts.lean').read_text())
