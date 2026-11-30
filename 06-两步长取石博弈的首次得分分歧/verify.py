"""Check the closed form against backward induction using Python 3.9+."""

import argparse
from itertools import product


# The first letter of a profile is the current player's tie preference.
PROFILES = tuple("".join(pair) for pair in product("FA", repeat=2))


def game_table(small, large, last_heap):
    """Compute Definition 2 directly, without using the proposed formula."""
    tables = {profile: [] for profile in PROFILES}
    for heap in range(last_heap + 1):
        for profile in PROFILES:
            replies = tables[profile[::-1]]
            candidates = []
            for move in (small, large):
                if move <= heap:
                    their_score, my_future_score = replies[heap - move]
                    candidates.append((move + my_future_score, their_score))

            if not candidates:
                payoff = (0, 0)
            elif profile[0] == "F":
                payoff = max(candidates)
            else:
                payoff = max(candidates, key=lambda p: (p[0], -p[1]))
            tables[profile].append(payoff)
    return tables


def common_payoff(a, b, h):
    """Closed form within the region proved in proof.md."""
    d = b - a
    block, r = divmod(h, b)
    q, odd = divmod(block, 2)
    # The first term of a, a-d, ... that is at most r.
    j = max(0, (a - r + d - 1) // d)
    extra = max(0, a - j * d) if j <= q else 0
    baseline = q * b
    if odd:
        return baseline + b, baseline + extra
    return baseline + extra, baseline


def check_rule(a, b):
    d = b - a
    n, t = divmod(a, d)
    cutoff = (n + 2) * a + n * b
    # In the infinite, discrepancy-free case include several full blocks
    # beyond q=n, where all positive terms of the progression are available.
    last_heap = cutoff if t else (2 * n + 6) * b - 1
    tables = game_table(a, b, last_heap)
    for h in range(last_heap + 1):
        for profile in PROFILES:
            if t and h == cutoff:
                second = n * b + (t if profile[0] == "F" else 0)
                expected = n * b + a, second
            else:
                expected = common_payoff(a, b, h)
            actual = tables[profile][h]
            if expected != actual:
                raise AssertionError((a, b, h, profile, expected, actual))
    return last_heap + 1, bool(t)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-small", type=int, default=60)
    args = parser.parse_args()
    if args.max_small < 1:
        parser.error("--max-small must be positive")

    cases = 0
    split_rules = 0
    rules = 0
    for a in range(1, args.max_small + 1):
        for b in range(a + 1, 2 * a + 1):
            count, splits = check_rule(a, b)
            cases += count
            rules += 1
            split_rules += splits

    print(f"1 <= a <= {args.max_small}, a < b <= 2a")
    print(f"move sets: {rules} ({split_rules} with first discrepancy, "
          f"{rules - split_rules} discrepancy-free)")
    print(f"(a, b, h) cases: {cases}")
    print(f"profile payoff pairs checked: {len(PROFILES) * cases}")
    for a, b in ((3, 5), (8, 11)):
        n = a // (b - a)
        h = (n + 2) * a + n * b
        tables = game_table(a, b, h)
        print(f"moves=({a}, {b}) h={h}: FF={tables['FF'][h]} AA={tables['AA'][h]}")
    print("OK")


if __name__ == "__main__":
    main()
