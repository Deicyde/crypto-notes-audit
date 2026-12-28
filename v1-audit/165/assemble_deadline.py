"""Reuse the unchanged parts of the two quantifier eliminations, at the pinned revision."""
from pathlib import Path
from subprocess import check_output
import sys
pin='a9d52cd52f439085d5bcb306a8c318cd258878e9'
file='notes/000165-ram-nondeterministic-linear-time/lean/RamLinearTime/Separation.lean'
src=check_output(['git','-C',sys.argv[1],'show',pin+':'+file]).decode().splitlines()
s=Path(__file__).with_name('Deadline.lean').read_text()
for tag,a,b in [('removals',16,84),('easy',158,159),('phase',94,114),('budget',118,123),('absorb',125,129),('hierarchy',135,136),
                ('machine',138,140),('bit',143,144),('witness',149,150),('contradiction',152,156)]:
    part='\n'.join(src[a-1:b])
    if tag=='absorb':
        assert part.count('(K₀ + 1)')==2
        part=part.replace('(K₀ + 1)','(2 * (K₀ + 1))')
    assert s.count('-- @'+tag)==1
    s=s.replace('-- @'+tag,part)
assert '-- @' not in s
print(s)
