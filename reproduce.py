"""Verify this distribution and run its checks in a disposable copy."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent


def verify(work):
    manifest = json.loads((ROOT / "manifest.json").read_bytes())
    folder = ROOT / "replication"
    if folder.is_symlink() or not folder.is_dir():
        raise ValueError("Missing or unsafe replication directory")
    found = set()
    for f in folder.rglob("*"):
        if f.is_symlink():
            raise ValueError("Unexpected link in replication files")
        if not f.is_dir():
            found.add(f.relative_to(ROOT).as_posix())
    expected = manifest["files"]
    if found != {key for key in expected if key.startswith("replication/")}:
        raise ValueError("Unexpected or missing replication file")
    for name, spec in expected.items():
        f = ROOT / name
        if (not f.is_relative_to(ROOT) or f.relative_to(ROOT).as_posix() != name
                or f.resolve() != f or not f.is_file()):
            raise ValueError("Missing or unsafe path " + name)
        data = f.read_bytes()
        if spec != {"bytes": len(data), "sha256": sha256(data).hexdigest()}:
            raise ValueError("Manifest mismatch for " + name)
        if work and (name in found or name == "checks.py"):
            target = work / name
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as stream:
                stream.write(data)
    print(f"Distribution checksums match for {len(expected)} files.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify files without running the study")
    args = parser.parse_args()
    if not __debug__ or sys.version_info < (3, 9):
        parser.error("Use Python 3.9 or later with assertions enabled.")
    if args.check:
        verify(None)
        return
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        verify(root)
        for name in ("replay.py", "../checks.py"):
            subprocess.run([sys.executable, "-IBSu", name], cwd=root / "replication", check=True)
    print("PASS. Offline replication and manuscript checks agree.")


if __name__ == "__main__":
    main()
