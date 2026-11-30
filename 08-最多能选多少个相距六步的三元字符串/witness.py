"""Check the eight-word construction with the ordinary edit-distance recurrence."""
from collections import Counter
from itertools import combinations

WORDS = (
    "",
    "000000",
    "22222200",
    "22001111",
    "22110022",
    "11111100",
    "10202122",
    "01212011",
)


def edit_distance(a, b):
    table = [list(range(len(b) + 1))]
    for i, x in enumerate(a, 1):
        row = [i]
        for j, y in enumerate(b, 1):
            row.append(min(
                row[-1] + 1,                 # insert y
                table[-1][j] + 1,            # delete x
                table[-1][j - 1] + (x != y), # match or substitute
            ))
        table.append(row)
    return table[-1][-1]


def main():
    if len(set(WORDS)) != 8 or max(map(len, WORDS)) != 8:
        raise ValueError("Unexpected code size or maximum word length")
    if any(set(word) - set("012") for word in WORDS):
        raise ValueError("A word is outside the ternary alphabet")
    counts = Counter(edit_distance(a, b) for a, b in combinations(WORDS, 2))
    print("Pair counts by edit distance:", dict(sorted(counts.items())))
    if min(counts) < 6:
        raise ValueError("Minimum distance is below six")


if __name__ == "__main__":
    main()
