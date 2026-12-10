"""Rebuild the Lean proofs listed in Audit.lean and check their axiom dependencies."""
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
AUDIT = HERE / "Audit.lean"


def main():
    version = subprocess.check_output(["lean", "--version"], cwd=HERE, text=True)
    if "version 4.19.0," not in version:
        raise SystemExit(f"These proofs use Lean 4.19.0. Found {version.strip()}")
    files = {p.stem: p for entry in range(19, 24)
             for p in ROOT.glob(f"{entry}-*/*.lean")}
    imports = re.findall(r"^import (\S+)$", AUDIT.read_text(), flags=re.MULTILINE)
    modules = [name for name in imports if name in files]
    if set(modules) != set(files):
        raise SystemExit(f"Missing audit imports: {set(files) - set(modules)}")
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for name in modules:
            src = files[name]
            print(f"Building {src.relative_to(ROOT)}", flush=True)
            subprocess.run(["lean", "--root=" + str(src.parent), "-DwarningAsError=true",
                            "-o", str(Path(tmp) / f"{name}.olean"), str(src)],
                           env=env, cwd=HERE, check=True)
        subprocess.run(["lean", "-DwarningAsError=true", str(AUDIT)],
                       env=env, cwd=HERE, check=True)


if __name__ == "__main__":
    main()
