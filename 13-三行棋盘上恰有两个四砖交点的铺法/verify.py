"""Check Mathar's tiling counts by placing straight triominoes on 3-by-n grids."""

import argparse
from collections import Counter


# Mathar, arXiv:1311.6135, Table 25 (p. 18), t=2 column, widths 1 through 38.
TABLE_25_TWO_CROSSINGS = (
    0, 0, 0, 0, 0, 1, 1, 2, 2, 4, 6, 10, 14, 22, 32, 50, 72, 108, 156,
    232, 336, 493, 711, 1036, 1492, 2161, 3103, 4472, 6408, 9201, 13155,
    18828, 26864, 38349, 54615, 77788, 110592, 157210,
)


def symmetry_maps(n):
    """Each permutation lists the old cell at each new cell, in row-major order."""
    maps = set()
    for transpose in ([False, True] if n == 3 else [False]):
        for flip_row in (False, True):
            for flip_col in (False, True):
                order = []
                for row in range(3):
                    for col in range(n):
                        r, c = (col, row) if transpose else (row, col)
                        r = 2 - r if flip_row else r
                        c = n - 1 - c if flip_col else c
                        order.append(r * n + c)
                maps.add(tuple(order))
    return maps


def geometric_count(n):
    board = [-1] * (3 * n)
    symmetries = symmetry_maps(n)
    orbits = set()
    histogram = Counter()
    corners = [row * n + col for row in range(2) for col in range(n - 1)]

    def record():
        crossings = sum(
            len({board[i], board[i + 1], board[i + n], board[i + n + 1]}) == 4
            for i in corners
        )
        histogram[crossings] += 1
        if crossings != 2:
            return
        # Relabel the transformed tiles by first cell, independent of placement order.
        images = []
        for order in symmetries:
            labels = {}
            images.append(tuple(labels.setdefault(board[i], len(labels)) for i in order))
        orbits.add(min(images))

    def place(tile):
        try:
            i = board.index(-1)
        except ValueError:
            record()
            return
        row, col = divmod(i, n)
        starts = []
        if col + 2 < n:
            starts.append((i, i + 1, i + 2))
        if row == 0:
            starts.append((i, i + n, i + 2 * n))
        for cells in starts:
            if all(board[j] == -1 for j in cells):
                for j in cells:
                    board[j] = tile
                place(tile + 1)
                for j in cells:
                    board[j] = -1

    place(0)
    return histogram, len(orbits)


def series_coefficients(limit):
    """Expand Eqs. (29), (30), (36) and the corrected expression as formal series."""
    # u = 1/(1-z-z^4), v = 1/(1-z^2-z^8), w = u^2.
    def reciprocal(first, second):
        coeffs = [1]
        for k in range(1, limit + 1):
            coeffs.append(sum(coeffs[k - shift] for shift in (first, second) if k >= shift))
        return coeffs

    def at(coefficients, k):
        return coefficients[k] if k >= 0 else 0

    u = reciprocal(1, 4)
    v = reciprocal(2, 8)
    w = [sum(u[i] * u[k - i] for i in range(k + 1)) for k in range(limit + 1)]
    # Eq. (29) is (1+z^3)u. Eq. (30) starts at T_2=z^6 u^2.
    histograms = [{0: u[n] + at(u, n - 3)} for n in range(limit + 1)]
    oriented = [at(w, n - 6) for n in range(limit + 1)]
    for k in range(1, limit // 3):
        for n, value in enumerate(oriented):
            if value:
                histograms[n][2 * k] = value
        # Eq. (30) gives (1-z-z^4) T_(2k+2) = z^3 (1-z) T_(2k).
        next_oriented = []
        for n in range(limit + 1):
            value = at(oriented, n - 3) - at(oriented, n - 4)
            next_oriented.append(value + at(next_oriented, n - 1) + at(next_oriented, n - 4))
        oriented = next_oriented
    for n in range(limit + 1):
        printed = at(w, n - 2) - at(w, n - 3) + at(u, n - 2) + at(v, n - 6)
        corrected = at(w, n - 6) + at(v, n - 6)
        if printed % 2 or corrected % 2:
            raise ArithmeticError(f"nonintegral coefficient at width {n}")
        yield histograms[n], printed // 2, corrected // 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=22)
    limit = parser.parse_args().max_n
    if limit < 0:
        parser.error("--max-n must be nonnegative")
    table_end = len(TABLE_25_TWO_CROSSINGS)
    coefficients = list(series_coefficients(max(limit, table_end)))
    for n, published in enumerate(TABLE_25_TWO_CROSSINGS, start=1):
        corrected = coefficients[n][2]
        if corrected != published:
            raise AssertionError(f"Table 25 at n={n}: {published} != {corrected}")
    print(f"Corrected series agrees with all {table_end} published counts in Table 25, t=2.")
    print("n  all_tilings  two_crossings_up_to_symmetry  Eq36  corrected")
    grand_total = 0
    for n in range(limit + 1):
        expected, printed, corrected = coefficients[n]
        histogram, orbits = geometric_count(n)
        total = sum(histogram.values())
        grand_total += total
        print(n, total, orbits, printed, corrected, sep="\t")
        if dict(histogram) != expected:
            raise AssertionError(f"oriented counts at n={n}: {dict(histogram)} != {expected}")
        if orbits != corrected or ((orbits != printed) != (n >= 2)):
            raise AssertionError(f"unexpected coefficient comparison at n={n}")
    print(f"Verified {grand_total} tilings at {limit + 1} widths, including the empty board.")


if __name__ == "__main__":
    main()
