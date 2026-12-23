"""Run Note 17's check.py and give the final process verdict a precise scope."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


# The drivers at the repository root and in Note 17 have different semantics.
# Refuse to label an unrecognised driver as this version of the Note 17 check.
DRIVER = "5af57ac71ba2fd331868041f532c352fdb72a8c3239615927534ffac6d9b81c0"


def report(project, groups, status, code):
    """A failed project run may have stopped before coverage was checked."""
    return {
        "project": project,
        "scope": "selected" if groups else "project",
        "groups": groups,
        "project_coverage": ("not_requested" if groups else
                             "confirmed" if status == "passed" else "not_confirmed"),
        "status": status,
        "exit_code": code,
    }


def run(folder, project, groups):
    try:
        if not (folder / "check.py").is_file():
            raise FileNotFoundError("No check.py in the supplied checker directory")
        if hashlib.sha256((folder / "check.py").read_bytes()).hexdigest() != DRIVER:
            print("Expected Note 17 check.py at the audited revision.", file=sys.stderr, flush=True)
            return report(project, groups, "wrong_driver", 126)
        # Keep diagnostics and normal output live. Only the final return
        # code counts, after the driver has joined workers and cleaned up.
        child = subprocess.run([sys.executable, "-B", "check.py", project, *groups], cwd=folder)
    except OSError as error:
        print(error, file=sys.stderr, flush=True)
        return report(project, groups, "launch_error", 127)
    except KeyboardInterrupt:
        return report(project, groups, "interrupted", 130)
    if child.returncode < 0:
        return report(project, groups, "terminated", 128 - child.returncode)
    return report(project, groups, "failed" if child.returncode else "passed", child.returncode)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="trusted Note 17 lean directory containing check.py")
    parser.add_argument("project", help="project name, e.g. pke-from-three-xors")
    parser.add_argument("groups", nargs="*", help="omit to request the entire project")
    args = parser.parse_args()
    result = run(args.directory.resolve(), args.project, args.groups)
    print("\nCHECK_RESULT " + json.dumps(result, sort_keys=True), flush=True)
    return result["exit_code"]


if __name__ == "__main__":
    sys.exit(main())
