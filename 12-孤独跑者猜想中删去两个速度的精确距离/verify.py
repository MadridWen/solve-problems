"""Exact formula and independent finite checks. Run with Python 3."""

from fractions import Fraction
from itertools import combinations
from math import gcd


def deletion_value(n, r, s):
    """Optimal clearance for [1,n] with r,s deleted, where 1 <= r < s <= n."""
    if not (n >= 3 and 1 <= r < s <= n):
        raise ValueError("expected n >= 3 and 1 <= r < s <= n")
    candidates = [Fraction(1, n + 1)]
    for q in (r, s):
        neighbor = next((d for d in range(n - q + 1, n + 1)
                         if d not in (r, s) and gcd(q, d) == 1), None)
        if neighbor is None:
            continue
        k = 3 if 2 * q in (r, s) else 2
        if k * q <= n:
            candidates.append(Fraction(k, k * q + neighbor))
        else:
            candidates.append(Fraction(1, q))
    if r + s > n and gcd(r, s) == 1:
        candidates.append(Fraction(2, r + s) if 2 * r <= n else Fraction(1, r))
    return max(candidates)


def ranked_times(n):
    # All maxima occur at a/b with b <= 2*n. Reflection allows a/b <= 1/2.
    rows = []
    for b in range(2, 2 * n + 1):
        for a in range(1, b // 2 + 1):
            if gcd(a, b) != 1:
                continue
            distances = []
            for v in range(1, n + 1):
                residue = a * v % b
                distances.append((min(residue, b - residue), v))
            first, second, third = sorted(distances)[:3]
            rows.append((b, first, second, third))
    return rows


def exhaustive_value(rows, r, s):
    best_num, best_den = 0, 1
    for b, first, second, third in rows:
        num, v = first
        if v == r or v == s:
            num, v = second
            if v == r or v == s:
                num = third[0]
        if num * best_den > best_num * b:
            best_num, best_den = num, b
    return Fraction(best_num, best_den)


def run_checks(limit=40):
    count = 0
    for n in range(3, limit + 1):
        rows = ranked_times(n)
        tight = []
        nonstandard = []
        for r, s in combinations(range(1, n + 1), 2):
            value = exhaustive_value(rows, r, s)
            assert value == deletion_value(n, r, s), (n, r, s, value)
            assert value >= Fraction(1, n - 1), (n, r, s, value)
            if value == Fraction(1, n - 1):
                tight.append((r, s))
            if (r, s) != (n - 1, n):
                nonstandard.append(value)
            count += 1
        if n == 3:
            expected = [(1, 2), (1, 3), (2, 3)]
        elif n == 4:
            expected = [(1, 3), (3, 4)]
        else:
            expected = [(n - 1, n)]
        assert tight == expected, (n, tight)
        if n <= 7:
            print(f"N={n}, tight={tight}, minimum for other than last two={min(nonstandard)}")
    print(f"Exact comparisons passed: {count}, 3 <= N <= {limit}")


if __name__ == "__main__":
    run_checks()
