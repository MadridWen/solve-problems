"""Regenerate certificates.json with a deterministic exact-cover search."""

import json
from functools import lru_cache
from typing import NamedTuple

from verify import CERTIFICATE_RANGES


class Row(NamedTuple):
    points: int
    modulus_bit: int
    lane: int
    modulus: int
    first: int


def candidate_rows(lengths, min_modulus, avoid_three):
    """Index each candidate congruence by the positions it covers."""
    options = [[] for _ in range(sum(lengths))]
    offset = 0
    for lane, n in enumerate(lengths):
        for modulus in range(min_modulus, n):
            if avoid_three and modulus % 3 == 0:
                continue
            for first in range(1, min(modulus, n - modulus) + 1):
                positions = range(offset + first - 1, offset + n, modulus)
                points = sum(1 << pos for pos in positions)
                row = Row(points, 1 << modulus, lane, modulus, first)
                for pos in positions:
                    options[pos].append(row)
        offset += n
    for choices in options:
        choices.sort(key=lambda row: (-row.points.bit_count(), row.modulus))
    return options


def find_compact_covers(lengths, min_modulus=2, avoid_three=False):
    options = candidate_rows(lengths, min_modulus, avoid_three)

    @lru_cache(maxsize=100_000)
    def search(uncovered, used_moduli):
        if not uncovered:
            return ()

        remaining = uncovered
        fewest = None
        while remaining:
            point = remaining & -remaining
            remaining ^= point
            choices = []
            for row in options[point.bit_length() - 1]:
                if row.modulus_bit & used_moduli or row.points & uncovered != row.points:
                    continue
                choices.append(row)
                if fewest is not None and len(choices) >= len(fewest):
                    break
            if not choices:
                return None
            if fewest is None or len(choices) < len(fewest):
                fewest = choices
                if len(fewest) == 1:
                    break

        for row in fewest:
            result = search(uncovered ^ row.points, used_moduli | row.modulus_bit)
            if result is not None:
                return (row,) + result
        return None

    solution = search((1 << len(options)) - 1, 0)
    search.cache_clear()
    if solution is None:
        raise ValueError(f"no certificate for {lengths}")
    return [
        [row.modulus for row in sorted(solution, key=lambda row: row.first) if row.lane == lane]
        for lane in range(len(lengths))
    ]


def generate():
    for family, lengths in CERTIFICATE_RANGES.items():
        rows = {}
        for n in lengths:
            if family == "minimum_3":
                rows[n], = find_compact_covers((n,), min_modulus=3)
            elif family == "no_multiple_of_3":
                rows[n], = find_compact_covers((n,), avoid_three=True)
            elif family == "disjoint_equal_lengths":
                rows[n] = find_compact_covers((n, n))
            elif family == "disjoint_adjacent_lengths":
                rows[n] = find_compact_covers((n, n + 1))
        yield family, rows


def main():
    groups = []
    for family, rows in generate():
        entries = [f'    "{n}": {json.dumps(row)}' for n, row in rows.items()]
        groups.append(f'  "{family}": {{\n' + ",\n".join(entries) + "\n  }")
    print("{\n" + ",\n".join(groups) + "\n}")


if __name__ == "__main__":
    main()
