"""Count the cases outside the two named categories, then run a small parser check."""
from pathlib import Path
import os, re, subprocess, sys
note, root = (Path(x).resolve() for x in sys.argv[1:3])
published = (note/'results/processors.txt').read_text().splitlines()
total = 0
for arch, number, missing in [('x86',24,100),('AArch64',123,5)]:
    s = published[number-1]
    assert s.startswith('decoder and parser, all lists:')
    lines, unread, compared, differ = [int(x) for x in re.findall(r'\d+', s)]
    assert lines - unread - compared == missing and differ == 0
    total += compared
    print(f'{arch}: {lines} lines - {unread} unread - {compared} compared = {missing} unclassified in the summary')
assert total == 27154
print(f'Published number of comparisons is correct: {total}.')
# The first three forms come from test/a64/hand.txt. The fourth is a positive control.
# Bytes are little-endian AArch64 encodings. Independently obtained using
# clang -target arm64-apple-macos -c and otool -t. No register or memory access occurs.
hand = (note/'test/a64/hand.txt').read_text().splitlines()
examples = [('41044091',hand[431]), ('41fc7fd1',hand[432]), ('41084071',hand[433]),
            ('41040091','add x1, x2, #1')]
assert [s for _,s in examples[:3]] == ['add x1, x2, #4096','sub x1, x2, #16773120','subs w1, w2, #8192']
payload = ''.join(f'{b}\t{s}\t12\n' for b,s in examples)
env = dict(os.environ,LEAN_PATH=str(root/'.lake/build/lib/lean'))
p = subprocess.run(['lean','-j1','--run','tools/Agree.lean','a64'], cwd=root, env=env,
                   text=True, input=payload, capture_output=True, check=True)
rows = [s for s in p.stdout.splitlines() if not s.startswith('ROW ')]
assert rows == [f'NOT PARSED {b}\t{s}\t12' for b,s in examples[:3]]+['lines 4, unread 0, compared 1, differ 0'], rows
print('Four-input demonstration, decoder-row inventory omitted:')
print(*rows,sep='\n')
print('This demonstrates the category. The published totals alone do not identify every skipped line.')
