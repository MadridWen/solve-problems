"""i-Mark({1,3},{2,3}). Run with Python 3.9+ and no dependencies."""
from functools import lru_cache
from itertools import product

SEEDS = tuple(product(range(1, 5), (0,), range(1, 4)))


def mex(options):
    i = 0
    while i in options:
        i += 1
    return i


def table(limit):
    """Direct definition. Position zero has no division moves."""
    g = [0]
    for n in range(1, limit + 1):
        moves = [g[n - s] for s in (1, 3) if n >= s]
        moves.extend(g[n // d] for d in (2, 3) if n % d == 0)
        g.append(mex(moves))
    return g


def guess(start, seed, end, true_value):
    """The division moves always use the true sequence, even inside this window."""
    h = list(seed)
    for n in range(start + 3, end + 1):
        opts = {h[-1], h[-3]}
        if n % 2 == 0:
            opts.add(true_value(n // 2))
        if n % 3 == 0:
            opts.add(true_value(n // 3))
        h.append(mex(opts))
    return h


BASE = table(28)


@lru_cache(None)
def fast(n):
    """Compute a single true value using the 23-step theorem."""
    if n < 0:
        raise ValueError("negative heap")
    if n < len(BASE):
        return BASE[n]
    start = 6 * ((n - 23) // 6)
    return guess(start, (1, 0, 1), n, fast)[-1]


def convergence(g, k):
    """Return the first offset with identical triples. Fail if 23 is insufficient."""
    start = 6 * k
    rows = [guess(start, seed, start + 25, g.__getitem__) for seed in SEEDS]
    if tuple(g[start:start + 3]) not in SEEDS:
        raise AssertionError(("true seed missing", k))
    for i in range(24):
        if all(row[i:i + 3] == g[start + i:start + i + 3] for row in rows):
            return i
    raise AssertionError(("not converged", k))


def verify_links():
    """Exhaust the local implications in Obstruction.link, including arbitrary X."""
    for c, d, e, x, y in product(range(5), repeat=5):
        b = mex({0, e})
        a, aa = (mex({0, c, d, z}) for z in (x, y))
        u, v = (mex({0, b, z}) for z in (a, aa))
        if u == v:
            continue
        if 3 - b in (c, d):
            raise AssertionError(("link", c, d, e, x, y))
        if b == 1:
            for f in range(5):
                if mex({0, u, f}) != mex({0, v, f}) and f != 1:
                    raise AssertionError(("second link", u, v, f))


def main():
    verify_links()
    k = 23897
    n = 6 * k
    g = table(n + 28)
    small = [convergence(g, j) for j in range(1, 10)]
    print("k = 1..9:", small)
    worst = max(convergence(g, j) for j in range(1, k + 1))
    if worst != 23 or convergence(g, k) != 23:
        raise AssertionError("sharpness check failed")
    print("maximum for k = 1..23897:", worst)
    rows = []
    for seed in [(1, 0, 1), (2, 0, 2)]:
        h = guess(n, seed, n + 25, g.__getitem__)
        print("start", n, "seed", seed, "offsets 22..25:", h[22:26])
        rows.append(h)
    if rows[0][22] == rows[1][22] or rows[0][23:] != rows[1][23:]:
        raise AssertionError("wrong witness")
    for i, v in enumerate(g):
        if fast(i) != v:
            raise AssertionError(("fast", i, fast(i), v))
    print("fast vs direct: OK through", len(g) - 1)
    fast.cache_clear()
    print("G(10^18) =", fast(10**18))


if __name__ == "__main__":
    main()
