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
