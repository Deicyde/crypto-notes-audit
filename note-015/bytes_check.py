"""Check note 15's published byte-test verdict and replay small reporting examples.

Run with Python 3.10 or newer. Pass a clean checkout of notes/000015-processor-model
inside the original crypto-notes project. No processor or external stepper is invoked.
"""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def main(note):
    result = (note / "results/bytes.txt").read_text()
    sweep = next(line for line in result.splitlines() if line.startswith("x64 sweep, s2n-bignum:"))
    print("Published row:", sweep)
    assert "4 with a difference" in sweep and "9 differ," in sweep
    assert result.strip().splitlines()[-1] == "PASS"
    print("Published verdict: PASS")
    validation = subprocess.run([sys.executable, "../../tools/check/record.py", "check", "bytes"],
                                cwd=note, capture_output=True, text=True)
    assert validation.returncode == 0 and "results/bytes.txt holds" in validation.stdout, validation
    print("Stored-record validator: results/bytes.txt holds (exit 0)")

    for key in ("x64 used, Ice Lake:", "a64 used, Neoverse V2:"):
        lines = result.splitlines()
        i = next(i for i, row in enumerate(lines) if row.startswith(key))
        used = int(re.search(r"(\d+) compared,", lines[i])[1])
        changed, compared = map(int, re.search(r"(\d+) of (\d+) encodings differ", lines[i+1]).groups())
        print(f"{key} {used} base encodings compared, {compared} eligible controls, "
              f"{changed} differ, {used - compared} fewer eligible controls.")
        print(f"  Conditional percentage {100*changed/compared:.2f}%, fraction of originals with "
              f"a detected change {100*changed/used:.2f}%.")
    with tempfile.TemporaryDirectory() as d:
        p = Path(d)
        cmd = [sys.executable, str(note/"test/bytes/cases.py")]
        env = dict(os.environ, SKIP="$^")
        def replay(keys, ips, outcomes, status):
            # Synthetic comparator records only. No input is run on a processor.
            # All 32 general registers and 32 vector registers are set to zero.
            fields = ' 0'*64
            def ready(ip):
                return f"ok {ip}{fields} m:"
            (p/"list").write_text("".join(f"{key} example\n" for key in dict.fromkeys(keys)))
            (p/"cases").write_text("".join(f"{key} - - 0{fields}\n" for key in keys))
            (p/"model").write_text("".join(f"{ready(ip)} | 0 f 0 0\n" for ip in ips))
            (p/"other").write_text("".join((f"{ready(ip)} | 0 -" if response == 'ok' else response)+"\n"
                                          for ip, response in zip(ips,outcomes)))
            short = subprocess.run(cmd+["short","a64","cases","model"],cwd=p, env=env,
                                   capture_output=True,text=True,check=True)
            (p/"short").write_text(short.stdout)
            run = subprocess.run(cmd+["compare","list","cases","short","other"],cwd=p,env=env,
                                 capture_output=True,text=True)
            print(f"  {run.stdout.strip()} (exit {run.returncode})")
            assert run.returncode == status
            return run.stdout
        print("Synthetic example A: one equal result, one incompatible result.")
        out = replay(["A", "B"],["12004", "12004"],["ok","fault no-result"],1)
        assert "1 with a difference" in out and "1 differ," in out
        print("Synthetic example B: a next address of 0x12000 equals the harness code address.")
        out = replay(["A","B"],["12004","12000"],["ok","ok"],0)
        assert "target beyond the address space 1" in out
        print("Synthetic example C: two results for the same encoding, one present, one unavailable.")
        out = replay(["A","A"],["12004","12004"],["ok","lacks"],0)
        assert "1 strings, 0 run, 1 compared" in out
    print("Only the published row, its verdict, validator result and control totals above "
          "come from the checked-in records. The synthetic examples test reporting semantics.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
