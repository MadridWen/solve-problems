"""Rebuild and kernel-replay the standalone Lean supplements using entry 15's pinned environment."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ENTRIES = ("01", "03", "04", "05", "06", "07", "08", "09", "10", "11", "12", "13")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("entries", nargs="*", help="two-digit entry numbers (default: all supplements)")
    parser.add_argument("--in-lake", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    numbers = args.entries or ENTRIES
    unknown = set(numbers) - set(ENTRIES)
    if unknown:
        parser.error("unsupported entry number(s): " + ", ".join(sorted(unknown)))

    environment = next(ROOT.glob("15-*/lean"))
    if not args.in_lake:
        command = ["lake", "env", sys.executable, str(Path(__file__).resolve()), "--in-lake", *numbers]
        return subprocess.run(command, cwd=environment).returncode

    with tempfile.TemporaryDirectory() as directory:
        output = Path(directory)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([str(output), env["LEAN_PATH"]])
        for number in numbers:
            folder = next(ROOT.glob(number + "-*"))
            sources = sorted(folder.glob("*.lean"))
            if not sources:
                raise FileNotFoundError(f"No Lean source in {folder}")
            for source in sources:
                module = source.stem
                print(f"[{number}] {source.name}", flush=True)
                subprocess.run(
                    ["lean", f"--root={folder}", "-DwarningAsError=true",
                     "-o", str(output / (module + ".olean")), str(source)],
                    cwd=environment, env=env, check=True,
                )
                subprocess.run(["leanchecker", "-v", module], cwd=environment, env=env, check=True)
    print(f"Verified {len(numbers)} entries.", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
