"""Finite check of the two special segment-prefixed NOP forms in note 15.
Read-only. Usage: python3 prefix_coverage.py path/to/notes/000015-processor-model
"""
from pathlib import Path
import itertools
import re
import sys
from ast import literal_eval

note = Path(sys.argv[1])
decoder = (note/'lean/Isa/X86/Decode.lean').read_text()
nops = [bytes(b) for b in literal_eval(re.search(r'def longNops : List Bytes := (.*)',decoder)[1])]
assert len(nops) == 2
legacy_prefixes = (b'', b'\x66', b'\xf2', b'\xf3')
rex = [b''] + [bytes([i]) for i in range(0x40,0x50)]
maps = (b'', b'\x0f', b'\x0f\x38', b'\x0f\x3a')
# The 4*17*4*256 legacy heads from lean/tools/Bytes.lean:73-75.
heads = [p+r+m+bytes([op]) for p,r,m,op in itertools.product(legacy_prefixes,rex,maps,range(256))]
assert len(heads) == 69632
used = set((note/'test/bytes/x64.txt').read_text().splitlines())
decoder_list = set((note/'test/x86/encodings.txt').read_text().splitlines())
for target in nops:
    # The three VEX/EVEX head families start with C5, C4 and 62.
    assert target[0] not in [0xc5,0xc4,0x62]
    assert target.hex() not in used and target.hex() in decoder_list
    matching = [h for h in heads if target.startswith(h) or h.startswith(target)]
    assert matching
    print(target.hex(), 'is in the decoder-only list and absent from the listed byte cases.')
    # One-bit controls use same-length mutations only (Bytes.lean:103-106).
    distances = [sum((x^y).bit_count() for x,y in zip(target, bytes.fromhex(b)))
                 for b in used if len(b) == 2*len(target)]
    print(f'  Closest same-length listed case differs in {min(distances)} bits.')
    assert min(distances)>1
    for h in matching:
        # Bytes.lean:88 appends x % 256, then the low byte of tail x.
        # For each of the 16 possible high nibbles of x, Bytes.lean:65-68
        # fixes the latter byte to one of the values below once x % 256 is fixed.
        assert len(h)+2 <= len(target)
        first,second=target[len(h):len(h)+2]
        allowed={0,0xff,0x80,0x7f,first%64,first}
        print(f'  {h.hex()} needs {first:02x} {second:02x};',
              'possible second bytes:', ' '.join(f'{k:02x}' for k in sorted(allowed)))
        assert second not in allowed
print('The normal byte sweep cannot generate either sequence, independently of JOBS and seed.')
print('The separate decoder test includes both strings. The one-bit byte controls cannot reach them.')
