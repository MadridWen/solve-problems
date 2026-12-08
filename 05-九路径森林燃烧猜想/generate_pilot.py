"""Emit the C++ witness data for NinePathPilotData.lean."""

import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

DIRECTORY = Path(__file__).resolve().parent


def critical_rows(count, lower, upper, mass):
    if count == 0:
        if mass == 0:
            yield ()
        return
    first_min = max(lower, mass - (count - 1) * upper)
    first_max = min(upper, mass // count)
    for first in range(first_min, first_max + 1):
        for rest in critical_rows(count - 1, first, upper, mass - first):
            yield (first, *rest)


def main():
    m = 25
    inputs = "".join(
        " ".join(map(str, (m, *lengths))) + "\n"
        for lengths in critical_rows(9, 68, 2 * m + 66, m * m)
    )
    with TemporaryDirectory() as temporary:
        build = Path(temporary)
        for name in ("export_certificates", "verify_critical", "verify_extensions"):
            subprocess.run(
                [os.getenv("CXX", "g++"), "-O3", "-std=c++17",
                 str(DIRECTORY / f"{name}.cpp"), "-o", str(build / name)],
                check=True,
            )
        masks = subprocess.run(
            [build / "export_certificates"], input=inputs, text=True,
            capture_output=True, check=True,
        ).stdout.splitlines()
        region = subprocess.check_output(
            [build / "verify_critical", "30", "68", "--region", "524382940", "4", "112"],
            text=True,
        ).strip()
        edges = subprocess.check_output(
            [build / "verify_extensions", "--children", "26"], text=True,
        ).splitlines()
        children = sorted({tuple(map(int, edge.split())) for edge in edges})
        child_masks = subprocess.run(
            [build / "export_certificates"], text=True, capture_output=True, check=True,
            input="".join(" ".join(map(str, child)) + "\n" for child in children),
        ).stdout.splitlines()

    print("import NinePathCertificate\n")
    print("/-! C++ witness data emitted by generate_pilot.py. -/\n")
    print("namespace NinePathInduction\n")
    print("def critical25Masks : List (List Nat) := [")
    print(",\n".join("  " + row for row in masks))
    print("]\n")
    print("def region30Data : RegionCertificate :=")
    print("  " + region.replace("), (", "),\n    ("))
    print("\ndef extension27Rows : List (List Nat × List Nat) := [")
    print(",\n".join(f"  ({list(child[1:])}, {row})"
                      for child, row in zip(children, child_masks, strict=True)))
    print("]")
    print("\nend NinePathInduction")


if __name__ == "__main__":
    main()
