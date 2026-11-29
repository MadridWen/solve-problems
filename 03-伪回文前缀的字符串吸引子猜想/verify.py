#!/usr/bin/env python3
"""Verify the length-36 counterexample and exhaust all shorter prefixes."""

from functools import cache
from itertools import product


COMPLEMENT = str.maketrans("01", "10")
COUNTEREXAMPLE = "010110010101100101101001101010011010"
ATTRACTOR = (5, 10, 17, 23, 29)
CERTIFICATE = (
    ("101011", (7,), (3, 14)),
    ("001010", (5,), (3, 14)),
    ("1100", (3, 11), (3, 14)),
    ("101101", (15,), (15, 20)),
    ("010100", (25,), (21, 32)),
    ("110101", (23,), (21, 32)),
    ("0011", (21, 29), (21, 32)),
)


def antimorphism(word: str, kind: str) -> str:
    reversed_word = word[::-1]
    return reversed_word if kind == "R" else reversed_word.translate(COMPLEMENT)


def closure(word: str, kind: str) -> str:
    for split in range(len(word) + 1):
        suffix = word[split:]
        if suffix == antimorphism(suffix, kind):
            return word + antimorphism(word[:split], kind)
    raise AssertionError("The empty suffix must match")


def stages(letters: str, kinds: str) -> list[str]:
    prefixes = []
    word = ""
    for letter, kind in zip(letters, kinds, strict=True):
        word = closure(word + letter, kind)
        prefixes.append(word)
    return prefixes


def factors_of_length(word: str, length: int) -> set[str]:
    return {word[start:start + length] for start in range(len(word) - length + 1)}


def factor_position_masks(word: str) -> dict[str, int]:
    masks: dict[str, int] = {}
    for start in range(len(word)):
        positions = 0
        for end in range(start, len(word)):
            positions |= 1 << end
            factor = word[start:end + 1]
            masks[factor] = masks.get(factor, 0) | positions
    return masks


def can_hit_all(masks: list[int], budget: int) -> bool:
    # Every solution must use a position from the first remaining mask.
    @cache
    def search(remaining: tuple[int, ...], positions_left: int) -> bool:
        if not remaining:
            return True
        if positions_left == 0:
            return False
        choices = remaining[0]
        while choices:
            position = choices & -choices
            choices ^= position
            unhit = tuple(mask for mask in remaining[1:] if not mask & position)
            if search(unhit, positions_left - 1):
                return True
        return False

    return search(tuple(sorted(set(masks), key=int.bit_count)), budget)


def generate_prefixes(max_length: int) -> list[set[str]]:
    by_length: list[set[str]] = [set() for _ in range(max_length + 1)]
    by_length[0].add("")
    extension_steps = tuple(product("01", "RE"))
    for words in by_length[:-1]:
        for word in words:
            for letter, kind in extension_steps:
                child = closure(word + letter, kind)
                if len(child) <= max_length:
                    by_length[len(child)].add(child)
    return by_length


def verify_certificate() -> None:
    assert stages("00101", "EEEER") == [
        "01", "0101", "0101100101", "010110010101100101", COUNTEREXAMPLE,
    ]
    assert stages("0101101", "REREEER") == [
        COUNTEREXAMPLE[:length] for length in (1, 2, 3, 4, 10, 18, 36)
    ]
    support_by_region: dict[tuple[int, int], list[set[int]]] = {}
    for factor, expected_starts, region in CERTIFICATE:
        starts = tuple(
            index for index in range(len(COUNTEREXAMPLE))
            if COUNTEREXAMPLE.startswith(factor, index)
        )
        assert starts == expected_starts
        support = {index for start in starts for index in range(start, start + len(factor))}
        assert support and support <= set(range(region[0], region[1] + 1))
        support_by_region.setdefault(region, []).append(support)

    left, middle, right = sorted(support_by_region)
    assert left[1] < middle[0] and middle[1] < right[0]
    assert not set.intersection(*support_by_region[left])
    assert not set.intersection(*support_by_region[right])
    assert len(support_by_region[middle]) == 1

    all_masks = factor_position_masks(COUNTEREXAMPLE)
    selected = sum(1 << position for position in ATTRACTOR)
    assert len(all_masks) == 500
    assert all(mask & selected for mask in all_masks.values())

    older_example = stages("1" * 9, "EERREERRE")[-1]
    assert len(older_example) == 290
    assert len(factors_of_length(older_example, 10)) == 42


def verify_shortest() -> None:
    prefixes = generate_prefixes(len(COUNTEREXAMPLE))
    shorter = sum(len(words) for words in prefixes[1:-1])
    assert shorter == 1780
    assert len(prefixes[-1]) == 176

    failures = [
        word for words in prefixes[1:] for word in words
        if not can_hit_all(list(factor_position_masks(word).values()), 4)
    ]
    assert sorted(failures) == [COUNTEREXAMPLE, COUNTEREXAMPLE.translate(COMPLEMENT)]
    print(f"Lengths 1–35: {shorter} distinct words, all admit at most 4 positions")
    print(f"Length 36: {len(prefixes[-1])} distinct words, {len(failures)} counterexamples")


if __name__ == "__main__":
    verify_certificate()
    print(f"Length-{len(COUNTEREXAMPLE)} witness has minimum attractor size {len(ATTRACTOR)}")
    print(f"Attractor positions (zero-based): {ATTRACTOR}")
    verify_shortest()
