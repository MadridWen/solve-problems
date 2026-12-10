"""Check Mathar 34 by placing actual rectangles, independently of the slab model."""

from collections import Counter
from itertools import product

HEIGHT = 7


def tilings(width):
    """Enumerate exact covers, with cells indexed by column first and row second."""
    all_cells = (1 << (HEIGHT * width)) - 1
    placements = []
    for col in range(width):
        for row in range(HEIGHT):
            options = []
            for height, length in ((2, 3), (3, 2)):
                if row + height <= HEIGHT and col + length <= width:
                    mask = sum(((1 << height) - 1) << (HEIGHT * x + row)
                               for x in range(col, col + length))
                    options.append((mask, (row, col, height, length)))
            placements.append(options)

    partial = []

    def extend(free):
        if not free:
            yield tuple(partial)
            return
        # Every earlier cell is already occupied. The next tile starts here.
        first = (free & -free).bit_length() - 1
        for mask, tile in placements[first]:
            if (free & mask) == mask:
                partial.append(tile)
                yield from extend(free ^ mask)
                partial.pop()

    yield from extend(all_cells)


def canonical(tiling, width):
    def transform(flip_rows, flip_cols):
        return tuple(sorted(
            (HEIGHT - row - height if flip_rows else row,
             width - col - length if flip_cols else col, height, length)
            for row, col, height, length in tiling
        ))
    return min(transform(r, c) for r, c in product((False, True), repeat=2))


def crossings(tiling):
    corners = Counter(
        (r, c) for row, col, height, length in tiling
        for r in (row, row + height) for c in (col, col + length)
    )
    return sum(count == 4 for count in corners.values())


def word_weight(word):
    internal = sum(abs(i - 1) for i in word)
    interfaces = sum(2 - abs(i - j) for i, j in zip(word, word[1:]))
    return internal + interfaces


def burnside_histogram(k):
    fixed_sum = Counter()
    for word in product(range(3), repeat=k):
        rev = word[::-1]
        comp = tuple(2 - i for i in word)
        stabilizer = 1 + (word == rev) + (word == comp) + (word == comp[::-1])
        fixed_sum[word_weight(word)] += stabilizer
    assert all(total % 4 == 0 for total in fixed_sum.values())
    return Counter({weight: total // 4 for weight, total in fixed_sum.items()})


def closed_form(k):
    return (3**k + 1 + 3**((k + 1) // 2) + 3**(k // 2)) // 4


def main():
    totals = []
    for width in range(37):
        orbits = set()
        labeled = 0
        for tiling in tilings(width):
            labeled += 1
            orbits.add(canonical(tiling, width))
        if width % 6:
            assert labeled == 0, width
            continue
        k = width // 6
        histogram = Counter(crossings(tiling) for tiling in orbits)
        assert labeled == 3**k, width
        assert len(orbits) == closed_form(k), width
        assert histogram == burnside_histogram(k), width
        totals.append(len(orbits))
    assert totals == [1, 2, 4, 10, 25, 70, 196]
    print("Exact covers and all crossing histograms agree for widths 0 through 36.")
    print("Orbit totals for widths 0, 6, ..., 36:", totals)


if __name__ == "__main__":
    main()
