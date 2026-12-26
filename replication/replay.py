"""Run the complete scientific checks from this directory, with no package installs."""
from pathlib import Path
import hashlib
import subprocess
import re
import sys


def run(*args):
    subprocess.run(args, cwd=ROOT, check=True)


ROOT = Path(__file__).resolve().parent
if __name__ == "__main__":
    version = subprocess.check_output(["lean", "--version"], text=True, cwd=ROOT)
    if "version 4.35.0," not in version:
        raise RuntimeError("use Lean 4.35.0")
    print(version.strip(), flush=True)
    src = "".join((ROOT / "proof" / name).read_text() for name in ("Audit.lean", "Tree.lean"))
    if re.search(r"\b(sorry|admit|axiom|unsafe)\b", src):
        raise RuntimeError("unexpected proof escape")
    run("lean", "-DwarningAsError=true", "proof/Audit.lean")
    run("lean", "-DwarningAsError=true", "proof/Tree.lean")
    print(len(re.findall("^theorem ", src, re.M)), "Lean theorems checked", flush=True)
    for script in ("code/check.py", "code/verify_counts.py", "code/paths.py", "code/audit_log.py", "code/populations.py",
                   "code/extensions.py", "code/regimes.py"):
        run(sys.executable, "-B", "-S", "-E", script)
    print("cases.csv", hashlib.sha256((ROOT / "code/cases.csv").read_bytes()).hexdigest())
