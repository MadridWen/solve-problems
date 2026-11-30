"""Build each chapter's Lean proofs and replay them with leanchecker."""

import os
from pathlib import Path
import subprocess
import tempfile


def main():
    root = Path(__file__).resolve().parent
    chapters = sorted(root.glob("[0-9][0-9]-*"))
    if len(chapters) != 10:
        raise ValueError(f"Expected 10 chapter directories, found {len(chapters)}")
    subprocess.run(["lean", "--version"], cwd=root, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        paths = []
        for chapter in chapters:
            sources = sorted(chapter.glob("*.lean"))
            if not sources:
                raise FileNotFoundError(f"No Lean source in {chapter.name}")
            output = Path(tmp) / chapter.name
            output.mkdir()
            paths.append(str(output))
            env = os.environ.copy()
            env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(output), env.get("LEAN_PATH")]))
            for source in sources:
                print(source.relative_to(root), flush=True)
                subprocess.run(
                    ["lean", f"--root={chapter}", "-DwarningAsError=true",
                     "-o", str(output / source.with_suffix(".olean").name), str(source)],
                    check=True, cwd=root, env=env,
                )
                subprocess.run(["leanchecker", source.stem], check=True, cwd=root, env=env)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [*paths, env.get("LEAN_PATH")]))
        subprocess.run(["lean", "-DwarningAsError=true", "Audit.lean"], cwd=root, env=env, check=True)
    print(f"All {len(chapters)} chapters passed.")


if __name__ == "__main__":
    main()
