"""Verify the finite certificates and construct covers for arbitrary n >= 17."""

import argparse
import json
from pathlib import Path


MIN_LENGTH = 17
AVOID_THREE_START = 41
AVOID_THREE_RECURSE = 81
MULTIPLES_OF_THREE_START = 114
MULTIPLES_OF_THREE_RECURSE = 340
CERTIFICATE_PATH = Path(__file__).with_name("certificates.json")

CERTIFICATE_RANGES = {
    "minimum_3": range(MIN_LENGTH, MULTIPLES_OF_THREE_START),
    "no_multiple_of_3": range(AVOID_THREE_START, AVOID_THREE_RECURSE),
    "disjoint_equal_lengths": range(38, 114),
    "disjoint_adjacent_lengths": range(38, 113),
}


def check_cover(n, cover):
    """Check explicit (modulus, residue) pairs against every point of [1, n]."""
    if not cover:
        raise ValueError(f"empty cover of length {n}")

    hits = [0] * (n + 1)
    moduli = set()
    for modulus, residue in cover:
        if not (2 <= modulus < n and 0 <= residue < modulus):
            raise ValueError(f"invalid congruence {(modulus, residue)} at length {n}")
        if modulus in moduli:
            raise ValueError(f"repeated modulus {modulus} at length {n}")
        moduli.add(modulus)

        points = range(residue or modulus, n + 1, modulus)
        if len(points) < 2:
            raise ValueError(f"fewer than two hits for {(modulus, residue)} at length {n}")
        for point in points:
            hits[point] += 1

    for point in range(1, n + 1):
        if hits[point] != 1:
            raise ValueError(f"point {point} at length {n} has {hits[point]} hits")
    return moduli


def expand_compact(n, moduli):
    """Assign each listed modulus to the least point still uncovered."""
    uncovered = set(range(1, n + 1))
    cover = []
    for modulus in moduli:
        if type(modulus) is not int or not 2 <= modulus < n or not uncovered:
            raise ValueError(f"invalid compact certificate at length {n}")
        residue = min(uncovered) % modulus
        cover.append((modulus, residue))
        uncovered.difference_update(range(residue or modulus, n + 1, modulus))
    return cover


def read_certificates():
    data = json.loads(CERTIFICATE_PATH.read_text(encoding="utf-8"))
    if data.keys() != CERTIFICATE_RANGES.keys():
        raise ValueError("unexpected certificate families")

    certificates = {}
    for family, lengths in CERTIFICATE_RANGES.items():
        rows = data[family]
        if rows.keys() != {str(n) for n in lengths}:
            raise ValueError(f"missing or unexpected lengths in {family}")

        certificates[family] = {}
        for n in lengths:
            if family in ("disjoint_equal_lengths", "disjoint_adjacent_lengths"):
                first_moduli, second_moduli = rows[str(n)]
                second_length = n + (family == "disjoint_adjacent_lengths")
                first = expand_compact(n, first_moduli)
                second = expand_compact(second_length, second_moduli)
                if check_cover(n, first) & check_cover(second_length, second):
                    raise ValueError(f"shared modulus in {family} at length {n}")
                certificates[family][n] = first, second
            else:
                cover = expand_compact(n, rows[str(n)])
                moduli = check_cover(n, cover)
                if family == "minimum_3" and min(moduli) < 3:
                    raise ValueError(f"modulus below 3 at length {n}")
                if family == "no_multiple_of_3" and any(m % 3 == 0 for m in moduli):
                    raise ValueError(f"multiple of 3 in the seed at length {n}")
                certificates[family][n] = cover
    return certificates


def lift(cover, scale, lane):
    """Push forward under y -> scale * (y - 1) + lane."""
    return [
        (scale * modulus, (scale * (residue - 1) + lane) % (scale * modulus))
        for modulus, residue in cover
    ]


def combine_three(first, first_lane, second, second_lane):
    remaining_lane = 6 - first_lane - second_lane
    return (
        [(3, remaining_lane % 3)]
        + lift(first, 3, first_lane)
        + lift(second, 3, second_lane)
    )


def avoid_multiples_of_three(n, seeds):
    if n < AVOID_THREE_RECURSE:
        return seeds[n]
    odd_lane = avoid_multiples_of_three((n + 1) // 2, seeds)
    return [(2, 0)] + lift(odd_lane, 2, 1)


def multiples_of_three(n, certificates):
    quotient, remainder = divmod(n, 3)
    if n < MULTIPLES_OF_THREE_RECURSE:
        if remainder == 0:
            first, second = certificates["disjoint_equal_lengths"][quotient]
            return combine_three(first, 1, second, 2)
        shorter, longer = certificates["disjoint_adjacent_lengths"][quotient]
        return combine_three(shorter, remainder + 1, longer, 1)

    first = multiples_of_three((n + 2) // 3, certificates)
    second = avoid_multiples_of_three((n + 1) // 3, certificates["no_multiple_of_3"])
    return combine_three(first, 1, second, 2)


def construct_cover(n, certificates):
    if n < MIN_LENGTH:
        raise ValueError(f"expected n >= {MIN_LENGTH}")
    if n < MULTIPLES_OF_THREE_START:
        return certificates["minimum_3"][n]
    return multiples_of_three(n, certificates)


def check_constructed_cover(n, cover):
    moduli = check_cover(n, cover)
    if min(moduli) < 3:
        raise ValueError(f"modulus below 3 at length {n}")
    if n >= MULTIPLES_OF_THREE_START and any(m % 3 for m in moduli):
        raise ValueError(f"modulus not divisible by 3 at length {n}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("length", type=int, nargs="?", help="print a cover of this length")
    action.add_argument("--through", type=int, help="test every length through this bound")
    args = parser.parse_args()
    bound = args.length if args.length is not None else args.through
    if bound is not None and bound < MIN_LENGTH:
        parser.error(f"expected a length >= {MIN_LENGTH}")

    certificates = read_certificates()
    if args.length is not None:
        cover = construct_cover(args.length, certificates)
        check_constructed_cover(args.length, cover)
        for modulus, residue in sorted(cover):
            print(f"x ≡ {residue} (mod {modulus})")
        return

    through = args.through if args.through is not None else 1000
    for n in range(MIN_LENGTH, through + 1):
        check_constructed_cover(n, construct_cover(n, certificates))
    count = sum(map(len, CERTIFICATE_RANGES.values()))
    print(f"Verified {count} certificate entries and covers for {MIN_LENGTH}..{through}.")


if __name__ == "__main__":
    main()
