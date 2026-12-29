"""Reproduce the two rows of Table 1 in arXiv:2503.23196 (Python 3.9+).

Offsets begin at zero. A seed covers offsets 0 and 1. This is independent
of the proof by flags: we propagate all possible mex values directly.
"""
from functools import lru_cache
from itertools import product


def mex(values):
    x = 0
    while x in values:
        x += 1
    return x


def divisions(d, n, value):
    return [value(n // q) for q in (3, d) if n > 0 and n % q == 0]


def direct(d, limit):
    g = bytearray()
    for n in range(limit + 1):
        options = divisions(d, n, g.__getitem__)
        if n >= 2:
            options.append(g[n - 2])
        g.append(mex(options))
    return g


def run(d, start, a, b, last, value):
    h = [a, b]
    for n in range(start + 2, start + last + 1):
        h.append(mex([h[-2]] + divisions(d, n, value)))
    return h


@lru_cache(None)
def fast(d, n):
    bound = {2: 14, 4: 18}[d]
    if n < bound:
        return direct(d, n)[n]
    # The upper theorem works for arbitrary guesses, also (0, 0).
    return run(d, n - bound, 0, 0, bound, lambda j: fast(d, j))[-1]


def check(d, bound, witness, limit=10**6):
    g = direct(d, limit + bound + 1)
    # For a fixed list of division values, precompute the image of each
    # subset of {0,1,2,3}. Bit v of a mask denotes the possible value v.
    images = {}
    moves = []
    seeds = bytearray()
    for n in range(len(g)):
        opts = tuple(divisions(d, n, g.__getitem__))
        if opts not in images:
            images[opts] = [
                sum(1 << z for z in {mex(opts + (v,)) for v in range(4) if mask & (1 << v)})
                for mask in range(16)
            ]
        moves.append(images[opts])
        degree = len(opts) + int(n >= 2)
        seeds.append((1 << (degree + 1)) - 1)

    worst = 0
    first = None
    for s in range(limit + 1):
        # Subtracting 2 keeps offsets of each parity independent. Equality
        # to the true value on two successive offsets is permanent.
        a, b = seeds[s], seeds[s + 1]
        for i in range(2, bound + 2):
            a, b = b, moves[s + i][a]
            if i >= 3 and a == 1 << g[s + i - 1] and b == 1 << g[s + i]:
                if i - 1 > worst:
                    worst, first = i - 1, s
                break
        else:
            raise AssertionError((d, s, a, b))
    if worst != bound:
        raise AssertionError((d, worst))
    print(f"D = {sorted([3, d])}, starts 0..{limit}: maximum {worst}, first at {first}")

    for b in (0, 1):
        row = run(d, witness, 0, b, bound + 1, g.__getitem__)
        print(f"  start {witness}, seed (0,{b}):", *row)
        if row[bound - 1] != 2 - b or row[bound:] != list(g[witness + bound:witness + bound + 2]):
            raise AssertionError("wrong witness")
    # Cross-check the propagation tables against individual trajectories.
    for s in range(128):
        for a, b in product(range(4), repeat=2):
            row = run(d, s, a, b, bound + 1, g.__getitem__)
            if row[bound:] != list(g[s + bound:s + bound + 2]):
                raise AssertionError((s, a, b))
    for n in range(10001):
        if fast(d, n) != g[n]:
            raise AssertionError((d, n))
    fast.cache_clear()
    print("  fast vs direct OK through 10000. G(10^18) =", fast(d, 10**18))


if __name__ == "__main__":
    check(2, 14, 2)
    check(4, 18, 3)
