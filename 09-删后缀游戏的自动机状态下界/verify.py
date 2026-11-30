"""Check the witness family directly against legal word-subtraction moves."""

import argparse
from itertools import product


def rules_for(n: int) -> tuple[str, ...]:
    """The all-zero rule and one rule for each nonfinal position of a 1."""
    return ("0" * n,) + tuple(
        "0" * i + "1" + "0" * (n - 1 - i) for i in range(n - 1)
    )


def witness(bits: tuple[int, ...]) -> str:
    n = len(bits)
    letters = ["0"] * (2 * n * n)
    for r, bit in enumerate(bits):
        position = (2 * r + 1) * n + r
        letters[position - 1] = str(bit)
    return "".join(letters)


def prefix_outcomes(word: str, rules: tuple[str, ...]) -> list[bool]:
    """Evaluate every prefix, with no assumptions about spacing or residues."""
    winning = [False]
    for end in range(1, len(word) + 1):
        winning.append(
            any(
                word.endswith(rule, 0, end) and not winning[end - len(rule)]
                for rule in rules
            )
        )
    return winning


def check(n: int) -> int:
    rules = rules_for(n)
    if len(set(rules)) != n or any(len(rule) != n for rule in rules):
        raise AssertionError(f"Wrong rule set for n={n}: {rules}")

    for bits in product((0, 1), repeat=n):
        word = witness(bits)
        # One game computation gives the result for each queried continuation.
        winning = prefix_outcomes(word + "0" * (n - 1), rules)
        observed = tuple(int(result) for result in winning[len(word):])
        if observed != bits:
            raise AssertionError(f"n={n}, bits={bits}, observed={observed}")
    return 2**n


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=10)
    args = parser.parse_args()
    if args.max_n < 1:
        parser.error("--max-n must be positive")

    witnesses = 0
    outcomes = 0
    for n in range(1, args.max_n + 1):
        count = check(n)
        witnesses += count
        outcomes += n * count
        print(f"n={n:2}: {count:5} distinguishable witnesses, {n * count:5} outcomes")
    print(f"Verified {witnesses} witnesses and {outcomes} outcomes.")


if __name__ == "__main__":
    main()
