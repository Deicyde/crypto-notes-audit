from pathlib import Path
import hashlib, subprocess, sys
rev = 'a9d52cd52f439085d5bcb306a8c318cd258878e9'
path = 'notes/000158-range-avoidance-ma-oracle/lean/RangeAvoidance/HardLanguage/StackMachine.lean'
src = subprocess.check_output(['git','-C',sys.argv[1],'show',rev+':'+path],text=True)
body = ''.join(src.splitlines(keepends=True)[17:47])
assert body.count('A.boolIndicator') == 1 and body.count('Lang') == 3
# The source uses the language only via its Boolean membership function.
body = body.replace('A.boolIndicator','A').replace('Lang','List Bool → Bool').replace('ℕ','Nat')
text = 'import Std\nnamespace RangeAvoidance.Stack\n' + body + '\nend RangeAvoidance.Stack\n'
Path('Machine.lean').write_text(text)
print('StackMachine.lean lines 18–47 with the oracle presented by its indicator', hashlib.sha256(text.encode()).hexdigest())
cpath = 'notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/Complexity/Definitions/Circuit.lean'
csrc = subprocess.check_output(['git','-C',sys.argv[1],'show',rev+':'+cpath],text=True)
Path('Circuit.lean').write_text(csrc)
print('Circuit.lean in full',hashlib.sha256(csrc.encode()).hexdigest())
spath = 'notes/000158-range-avoidance-ma-oracle/lean/RangeAvoidance/Definitions.lean'
ssrc = subprocess.check_output(['git','-C',sys.argv[1],'show',rev+':'+spath],text=True)
body = ''.join(ssrc.splitlines(keepends=True)[90:94])
assert body.count('A.boolIndicator') == body.count('Lang') == body.count('∑ j,') == 1
body = body.replace('A.boolIndicator','A').replace('Lang','Oracle').replace('ℕ','Nat')
body = body.replace('∑ j,','(List.ofFn fun j =>').replace(') ≤ s',')).sum ≤ s')
text = 'import Circuit\nimport Blocks\nnamespace RangeAvoidance.Stack\nopen Complexity\n' + body + '\nend RangeAvoidance.Stack\n'
Path('Size.lean').write_text(text)
print('Definitions.lean lines 91–94 with the indicator and a list sum',hashlib.sha256(text.encode()).hexdigest())
