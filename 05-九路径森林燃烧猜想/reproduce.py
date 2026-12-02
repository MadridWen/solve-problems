"""Rebuild both C++ verifiers and compare their complete results with counts.tsv."""

import csv
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

DIRECTORY = Path(__file__).resolve().parent


def output(command):
    return subprocess.check_output(command, cwd=DIRECTORY, text=True).splitlines()


def require_equal(label, actual, expected):
    if actual != expected:
        raise ValueError(f"{label}: computed {actual}, expected {expected}")


def main():
    with (DIRECTORY / "counts.tsv").open() as source:
        reference = [
            {column: int(value) for column, value in row.items()}
            for row in csv.DictReader(source, delimiter="\t")
        ]
    rounds = list(range(25, 37))
    require_equal("rounds", [row["rounds"] for row in reference], rounds)
    with TemporaryDirectory() as temporary:
        build = Path(temporary)
        for name in ("verify_critical", "verify_extensions"):
            subprocess.run(
                [os.getenv("CXX", "g++"), "-O3", "-std=c++17",
                 str(DIRECTORY / f"{name}.cpp"), "-o", str(build / name)],
                check=True,
            )

        independent = output([sys.executable, "count_obstructions.py"])
        extensions = output([build / "verify_extensions"])
        require_equal("independent row count", len(independent) - 1, len(rounds))
        require_equal("extension row count", len(extensions), len(rounds))
        for index, ref in enumerate(reference):
            m = ref["rounds"]
            totals = [int(v) for v in independent[index + 1].split()]
            require_equal(f"counts at {m}", totals, [
                m, ref["all_forests"], ref["all_obstructed"], ref["critical_forests"],
                ref["critical_obstructed"], ref["critical_partitioned"],
            ])
            edges = [int(v) for v in extensions[index].split()]
            require_equal(f"extensions from {m}", edges, [
                m, ref["all_obstructed"], ref["partitioned_extensions"], ref["obstructed_extensions"],
            ])
            lines = output([build / "verify_critical", str(m), "68"])
            require_equal(f"critical output rows at {m}", len(lines), 1)
            counts = dict(item.split("=") for item in lines[0].split())
            actual = [int(counts[k]) for k in ("rounds", "floor", "critical", "obstructed", "partitioned")]
            require_equal(f"critical partitions at {m}", actual, [
                m, 68, ref["critical_forests"], ref["critical_obstructed"], ref["critical_partitioned"],
            ])
            print(f"m={m}  counts, critical forests and extensions verified", flush=True)


if __name__ == "__main__":
    main()
