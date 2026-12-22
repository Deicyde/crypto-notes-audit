from pathlib import Path
import graphlib, os, re, subprocess, concurrent.futures, sys

w = Path(__file__).resolve().parent
n = w / "source/notes/000014-standards"
obj = w / "rebuild"
obj.mkdir(exist_ok=True)
lean = Path(os.environ["LEAN_BIN"]).resolve(strict=True)
env = {
    "PATH": "/usr/bin:/bin",
    "LEAN_PATH": str(obj),
    "LEAN_NUM_THREADS": "1",
    "TMPDIR": str(obj),
    "LANG": "en_US.UTF-8",
}
dirs = [n / "lean", n / "theorems"]
src = {
    ".".join(p.relative_to(d).with_suffix("").parts): (p, d)
    for d, a in zip(dirs, ["Standards", "Theorems"])
    for p in (d / a).rglob("*.lean")
}
imports = {
    m: set(re.findall(r"^(?:public )?import\s+([\w.]+)", p.read_text(), re.M))
    for m, (p, d) in src.items()
}
good = set()
while True:
    more = {m for m in src if imports[m] <= good and ".Kernel" not in m}
    if more == good:
        break
    good = more
priority = {"Standards.Rfc9846", "Standards.Rfc7515", "Standards.Rfc7516"}
for _ in range(30):
    priority.update(set().union(*(imports[m] for m in priority)))
if "focus" in sys.argv:
    good = priority
print(
    "Eligible modules",
    len(good),
    sum(m.startswith("Standards.") for m in good),
    flush=True,
)


def build(m):
    p, d = src[m]
    o = obj / (m.replace(".", "/") + ".olean")
    o.parent.mkdir(parents=True, exist_ok=True)
    if o.exists():
        return True
    res = subprocess.run(
        [str(lean), "-j1", "-DautoImplicit=false", "-o", str(o), str(p)],
        cwd=d,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if res.stdout:
        (obj / (m + ".log")).write_bytes(res.stdout)
    if res.returncode:
        print("FAIL", m, res.stdout.decode(errors="replace")[:350], flush=True)
    return res.returncode == 0


g = graphlib.TopologicalSorter({m: imports[m] for m in good})
g.prepare()
futs = {}
failed = set()
ok = set()
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    while g.is_active():
        for m in sorted(g.get_ready(), key=lambda m: (m not in priority, m)):
            if failed & imports[m]:
                failed.add(m)
                g.done(m)
                continue
            futs[pool.submit(build, m)] = m
        if not futs:
            continue
        for f in concurrent.futures.wait(
            futs, return_when=concurrent.futures.FIRST_COMPLETED
        )[0]:
            m = futs.pop(f)
            g.done(m)
            if f.result():
                ok.add(m)
            else:
                failed.add(m)
            if len(ok) % 30 == 0 or m in (
                "Standards.Rfc9846",
                "Standards.Rfc7515",
                "Standards.Rfc7516",
            ):
                print(len(ok), m, flush=True)
print("Built", len(ok), "failed incl. blocked", len(failed), flush=True)
(obj / "built.txt").write_text("\n".join(sorted(ok)) + "\n")

if failed:
    raise SystemExit(1)
