"""Reproduce how the two ARM hardware summaries and one emulator summary count an unmodeled load.
Usage: python3 replay.py path/to/notes/000015-processor-model [path/to/lean-build-root]
"""
from pathlib import Path
import re, os, struct, subprocess, tempfile, sys

note = Path(sys.argv[1]).resolve()
root = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else note / 'lean'
arch = note / 'test/a64'
used = (arch / 'used.txt').read_text().splitlines()
# Equivalent to the grep plus cat in test/run.sh lines 8 and 17.
forms = [s for s in used if re.search(r' [\{]?[zp][0-9]', s)]
forms += (arch / 'any.txt').read_text().splitlines()
load = 'ldr x1, [x2, #0xfffffff8]'
assert len(forms) == 32 and [s for s in forms if s.startswith('ldr ')] == [load]
print('The 32-form any-length list contains exactly one ldr:', load)
# Use the original awk reporting expression. Pass just one form in the
# synthetic tests, so the reporter also checks 96 records per form.
awk = '\n'.join((note / 'test/run.sh').read_text().splitlines()[24:26]).split("'")[1]
assert 'faults in both' in awk and 'y += $18' in awk

binary = root/'.lake/build/bin/difftest64'
cmd = [str(binary)] if binary.is_file() else ['lean','--run','tools/Difftest64.lean']
env = dict(os.environ, LEAN_PATH=str(root/'.lake/build/lib/lean'))
def judge(lines, vl, payload=b'', status=0):
    with tempfile.TemporaryDirectory() as td:
        f = Path(td)/'forms.txt'
        f.write_text('\n'.join(lines)+'\n')
        p = subprocess.run(cmd+[str(f),str(vl),'any'],cwd=root,
                           env=env,input=payload,stdout=subprocess.PIPE,check=False)
        assert p.returncode == status, (p.returncode,p.stdout)
        return p.stdout.decode()
def report(output):
    summary = '\n'.join(s.replace(',','') for s in output.splitlines() if s.startswith('forms '))+'\n'
    return subprocess.check_output(['awk','-v','l=synthetic','-v','n=96','-v','all=1',awk],
                                   input=summary,text=True).strip()
for filename, vl, start, end, run in [('processors',256,150,152,24),('processors',128,162,163,32),('emulators',256,19,20,32)]:
    logs = (note / ('results/'+filename+'.txt')).read_text().splitlines()
    print(f'\nPublished results/{filename}.txt, lines {start}-{end}')
    assert f'{run} run,' in logs[start-1] and f'{96*run} states' in logs[start-1]
    print('\n'.join(logs[start-1:end]))
    assert f'at {vl} bits' in logs[start-1] and '96 faults in both' in logs[start-1]
    assert logs[end-1].strip() == 'no state compared: ldr 1'
    catalog = judge(forms,vl)
    assert catalog.count('NOT MODELLED') == 5
    assert f'NOT MODELLED {load}: offset too large' in catalog
    print('Original Lean parser, without processor records:')
    print('\n'.join(s for s in catalog.splitlines() if s.startswith('NOT MODELLED')))
# test/a64/run.c documents outcome 1 = processor fault. Padding is zero.
# No inference about CPU behavior is made from the synthetic data.
payload = struct.pack('<840Q',0,1,0x1000,0x1004,*([0]*836))*96
for form, status in [(load,0),('add x0, x1, x2',1)]:
    print(f'\nSynthetic processor faults, form = {form!r}')
    result = judge([form],128,payload,status)
    print(result.strip())
    summary = report(result)
    print(summary)
    assert '96 faults in both' in summary and summary.endswith(f'{status} differ')
    if status == 0: assert 'NOT MODELLED' in result and 'ONLY FAULTS' in result
    else: assert 'the processor faults, the model doesn' in result
print('\nPASS. The processor-fault count is labeled as agreement even when the model is unavailable or explicitly disagrees.')
