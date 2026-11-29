"""Reproduce the natural densities of Tribonacci additive complexity.

Run with Python 3.9 or newer. Only the standard library is used.

The question is in Remark 19 of Popoli, Shallit and Stipulanti (2024),
https://doi.org/10.4230/LIPIcs.FSTTCS.2024.32 . The construction below
uses equation (18), Example 4 and Corollary 6 of Turek (2015),
https://cs.uwaterloo.ca/journals/JIS/VOL18/Turek/turek3.html .
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate


SUBSTITUTION = str.maketrans({"0": "01", "1": "02", "2": "0"})
STATE_ONE = frozenset({("0", "0"), ("01", "10"), ("02", "20")})
RESET_WORD = "0001010"


def check(condition, message):
    if not condition:
        raise AssertionError(message)


@lru_cache(maxsize=None)
def expand_pair(top, bottom, digit):
    """Apply Turek's digit transition and split at every equal-count prefix."""
    top = top.translate(SUBSTITUTION)
    bottom = bottom.translate(SUBSTITUTION)
    if digit == 1:
        check(bottom.startswith("0"), "Rotation must remove a leading zero")
        bottom = bottom[1:] + "0"
    letter_counts = [0, 0, 0]
    pieces = set()
    start = 0
    for end, (a, b) in enumerate(zip(top, bottom), start=1):
        letter_counts[int(a)] += 1
        letter_counts[int(b)] -= 1
        if not any(letter_counts):
            pieces.add((top[start:end], bottom[start:end]))
            start = end
    check(start == len(top) == len(bottom), "Unbalanced word pair")
    return frozenset(pieces)


def additive_complexity(pairs):
    """Project the relative Parikh vectors onto the letter weights (0, 1, 2)."""
    differences = {0}
    for top, bottom in pairs:
        differences.update(accumulate(int(b) - int(a) for a, b in zip(top, bottom)))
    return len(differences)


def build_automaton():
    # The empty pair set represents any all-zero prefix, including no input.
    states = [(frozenset(), 0)]
    state_ids = {states[0]: 0}
    rows = []
    outputs = []
    runs = []
    for pairs, trailing_ones in states:
        row = []
        for digit in (0, 1):
            if digit == 1 and trailing_ones == 2:
                row.append(None)
                continue
            if pairs:
                new_pairs = frozenset().union(
                    *(expand_pair(a, b, digit) for a, b in pairs)
                )
            else:
                new_pairs = STATE_ONE if digit else pairs
            new_state = (new_pairs, trailing_ones + 1 if digit else 0)
            if new_state not in state_ids:
                state_ids[new_state] = len(states)
                states.append(new_state)
            row.append(state_ids[new_state])
        rows.append(tuple(row))
        outputs.append(additive_complexity(pairs))
        runs.append(trailing_ones)
    return rows, outputs, runs


def minimize(rows, outputs, runs):
    """Moore refinement. A disallowed digit is distinct from any live state."""
    colors = outputs[:]
    while True:
        classes = {}
        refined = []
        for label, row in zip(outputs, rows):
            signature = (label, *(None if q is None else colors[q] for q in row))
            refined.append(classes.setdefault(signature, len(classes)))
        if refined == colors:
            break
        colors = refined
    representatives = [None] * len(classes)
    for i, group in enumerate(colors):
        row = tuple(None if j is None else colors[j] for j in rows[i])
        state = (row, outputs[i], runs[i])
        check(representatives[group] in (None, state), "Inconsistent quotient state")
        representatives[group] = state
    return tuple(zip(*representatives))


def check_reset(rows, runs):
    states = set(range(len(rows)))
    sizes = [len(states)]
    for digit in RESET_WORD:
        states = {rows[q][int(digit)] for q in states}
        check(None not in states, "Reset word must be legal from every state")
        sizes.append(len(states))
    check(len(states) == 1 and runs[next(iter(states))] == 0, "Reset failed")
    return sizes


def push(vector, rows):
    """Multiply a row vector by the digit-count matrix A."""
    result = [0] * len(rows)
    for count, row in zip(vector, rows):
        for destination in row:
            if destination is not None:
                result[destination] += count
    return result


def solve_unique(columns, rhs):
    """Solve a consistent full-column-rank rational system by elimination."""
    n = len(columns)
    aug = [list(map(Fraction, row)) for row in zip(*columns, rhs)]
    for col in range(n):
        pivot = next((i for i in range(col, len(aug)) if aug[i][col]), None)
        check(pivot is not None, "The normalized eigenvector is not unique")
        aug[col], aug[pivot] = aug[pivot], aug[col]
        scale = aug[col][col]
        aug[col][col:] = [x / scale for x in aug[col][col:]]
        for i in range(col + 1, len(aug)):
            scale = aug[i][col]
            if scale:
                aug[i][col:] = [
                    x - scale * y for x, y in zip(aug[i][col:], aug[col][col:])
                ]
    check(all(not any(row) for row in aug[n:]), "Inconsistent extra equations")
    solution = [Fraction(0)] * n
    for i in reversed(range(n)):
        solution[i] = aug[i][-1] - sum(aug[i][j] * solution[j] for j in range(i + 1, n))
    return solution


def density_coefficients(rows, outputs):
    # Let u^3 = 1-u-u^2, and w = a + b*u + c*u^2 with sum(w)=1.
    # w = u*w*A gives a=c*A, b=c*A^2-c*A, c*(A^3-A^2-A-I)=0.
    # The normalization adds sum(c)=0, sum(c*A)=sum(c*A^2)=1.
    size = len(rows)
    columns = []
    for q in range(size):
        unit = [0] * size
        unit[q] = 1
        first = push(unit, rows)
        second = push(first, rows)
        third = push(second, rows)
        cubic = [v3 - v2 - v1 - v0 for v3, v2, v1, v0 in zip(third, second, first, unit)]
        columns.append(cubic + [1, sum(first), sum(second)])
    c = solve_unique(columns, [0] * size + [0, 1, 1])
    a = push(c, rows)
    b = [x - y for x, y in zip(push(a, rows), a)]
    check(push([x - y for x, y in zip(b, c)], rows) == c, "Cubic identity failed")
    check((sum(a), sum(b), sum(c)) == (1, 0, 0), "Normalization failed")
    return {
        label: tuple(sum(v[i] for i in range(size) if outputs[i] == label) for v in (a, b, c))
        for label in sorted(set(outputs))
    }


def direct_window_check(rows, outputs, limit=1000):
    """Independently cover all true factors at every tested length."""
    seed = "0"
    for _ in range(4):
        seed = seed.translate(SUBSTITUTION)
    # Every adjacent pair arises inside a letter image or at a boundary.
    possible_pairs = {"00", "01", "02", "10", "20"}
    check({seed[i:i + 2] for i in range(len(seed) - 1)} == possible_pairs, "Pair cover failed")
    images = {letter: letter for letter in "012"}
    while min(map(len, images.values())) < limit:
        images = {a: image.translate(SUBSTITUTION) for a, image in images.items()}
    # Each tested factor fits into the images of two adjacent letters. The
    # prefix below contains such a block for every possible adjacent pair.
    prefix = "".join(images[a] for a in seed)
    sums = [0, *accumulate(map(int, prefix))]
    weights = [1, 2, 4]
    while weights[-1] < limit:
        weights.append(sum(weights[-3:]))
    histogram = Counter()
    first_seen = {}
    for length in range(1, limit + 1):
        q = 0
        remaining = length
        for weight in reversed(weights):
            digit = int(remaining >= weight)
            remaining -= digit * weight
            q = rows[q][digit]
            check(q is not None, "Illegal greedy numeral")
        count = len({sums[i + length] - sums[i] for i in range(len(sums) - length)})
        check(count == outputs[q], f"Direct window check failed at length {length}")
        histogram[count] += 1
        first_seen.setdefault(count, length)
    return len(prefix), dict(sorted(histogram.items())), dict(sorted(first_seen.items()))


def main():
    raw_rows, raw_outputs, raw_runs = build_automaton()
    rows, outputs, runs = minimize(raw_rows, raw_outputs, raw_runs)
    print("Reachable states:", len(raw_rows), "  Minimized states:", len(rows))
    print("Surviving states along", RESET_WORD, ":", check_reset(rows, runs))
    print("Exact coefficients below multiply 1, u, u^2 where u^3+u^2+u=1.")
    coefficients = density_coefficients(rows, outputs)
    u = 0.54  # Newton iteration is only for displaying the final percentages.
    for _ in range(5):
        u -= (u**3 + u**2 + u - 1) / (3 * u**2 + 2 * u + 1)
    for label, (a, b, c) in coefficients.items():
        print(f"{label}: ({a}, {b}, {c})   {100 * (a + b*u + c*u*u):.8f}%")
    length, histogram, first = direct_window_check(rows, outputs)
    print("Covering prefix length:", length)
    print("Independent direct check, n=1..1000:", histogram)
    print("First occurrence of each value:", first)


if __name__ == "__main__":
    main()
