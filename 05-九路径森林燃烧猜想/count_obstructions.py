"""Recount nine-path forests with all lengths >= 68, for 25 <= m <= 36.

Run with Python 3.11+ (standard library): python3 count_obstructions.py
A forest is one sorted tuple of nine lengths with total m^2. It is counted as
obstructed if the sum of the nine B_m values exceeds m. "bounded" imposes
the additional ceiling 2*m + 66. Burnability is checked by separate programs.
"""

from math import comb

PATHS = 9
MINIMUM = 68


def min_sources(m: int, length: int) -> int:
    """Smallest positive t of the right parity with length <= t*(2*m-t)."""
    for count in range(1 if length % 2 else 2, m + 1, 2):
        if length <= count * (2 * m - count):
            return count
    raise ValueError(f"unavailable path length {length} at m={m}")


def unpack(number: int, bits: int, m: int) -> tuple[int, int]:
    """Return the unconditional count and the count with sum(B_m) > m."""
    mask = (1 << bits) - 1
    total = obstructed = 0
    sources = 0
    while number:
        count = number & mask
        if count and sources % 2 != m % 2:
            raise ArithmeticError("source-count parity differs from length-sum parity")
        total += count
        if sources > m:
            obstructed += count
        number >>= bits
        sources += 1
    return total, obstructed


def partition_count(total: int, width: int) -> int:
    """Independent count of sorted nonnegative nine-tuples summing to total,
    with each entry <= width, i.e. partitions in a 9-by-width rectangle.
    """
    # The Gaussian binomial product is prod_{i=1}^9 (1-x^(width+i))/(1-x^i).
    # To any fixed degree, dividing by 1-x^i uses forward iteration and
    # multiplying by 1-x^(width+i) uses backward iteration.
    coefficients = [1] + [0] * total
    for i in range(1, PATHS + 1):
        for degree in range(i, total + 1):
            coefficients[degree] += coefficients[degree - i]
        for degree in range(total, width + i - 1, -1):
            coefficients[degree] -= coefficients[degree - width - i]
    return coefficients[total]


def layer_counts(m: int) -> tuple[tuple[int, int], tuple[int, int]]:
    excess = m * m - PATHS * MINIMUM
    bounded_width = min(excess, 2 * m + 66 - MINIMUM)

    # counts[k][s] encodes a polynomial: the coefficient at b counts all
    # sorted k-tuples already permitted with total excess s and sum(B_m) = b.
    # Any such tuple, for fixed k <= 9, injects into ordered nine-tuples
    # of nonnegative excesses with total <= excess by padding with zeros.
    # Stars and bars, including one slack variable, counts the latter by
    # C(excess+9,9). Using base 2^bits STRICTLY larger than that number
    # prevents carries even in intermediate additions. A left shift by bits*b
    # then multiplies the encoded polynomial by the monomial of degree b.
    bits = comb(excess + PATHS, PATHS).bit_length()
    counts = [[0] * (excess + 1) for _ in range(PATHS + 1)]
    counts[0][0] = 1
    bounded = None
    for size in range(excess + 1):
        shift = bits * min_sources(m, MINIMUM + size)
        # Add the new length in nondecreasing order. Ascending k allows
        # repeated copies. Removing one copy gives a unique predecessor.
        for k in range(1, PATHS + 1):
            source = counts[k - 1]
            target = counts[k]
            last = min((k - 1) * size, excess - size)
            for previous in range(last + 1):
                if source[previous]:
                    target[previous + size] += source[previous] << shift
        if size == bounded_width:
            bounded = unpack(counts[PATHS][excess], bits, m)

    full = unpack(counts[PATHS][excess], bits, m)
    if bounded is None or bounded[0] != partition_count(excess, bounded_width):
        raise ArithmeticError(f"bounded forest count disagrees at m={m}")
    if full[0] != partition_count(excess, excess) or bounded[1] > full[1]:
        raise ArithmeticError(f"unrestricted forest count disagrees at m={m}")
    return full, bounded


def main() -> None:
    print("m all all_obstructed bounded bounded_obstructed bounded_compatible")
    for m in range(25, 37):
        (total, obstructed), (bounded, bounded_obstructed) = layer_counts(m)
        print(m, total, obstructed, bounded, bounded_obstructed,
              bounded - bounded_obstructed, flush=True)
        if m == 36 and obstructed != 0:
            raise ArithmeticError("the induction uses zero obstructions at m=36")


if __name__ == "__main__":
    main()
