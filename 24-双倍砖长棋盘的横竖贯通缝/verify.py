"""Compare exact horizontal seam sets and vertical seam counts. Python 3.10+."""
from collections import Counter
from math import comb


def direct(k, n):
    # Column-major bitboard. Start each bar at the first uncovered cell.
    m = 2 * k
    full = (1 << (m * n)) - 1
    result = Counter()
    strip = (1 << (k - 1)) - 1
    across = sum(1 << (m * j) for j in range(k))

    def visit(used, rows, cols):
        if used == full:
            result[rows, cols.bit_count()] += 1
            return
        free = full ^ used
        i = (free & -free).bit_length() - 1
        x, y = divmod(i, m)
        if y <= k:
            bar = ((1 << k) - 1) << i
            if not used & bar:
                visit(used | bar, rows & ~(strip << y), cols)
        if x + k <= n:
            bar = across << i
            if not used & bar:
                visit(used | bar, rows, cols & ~(strip << x))

    visit(0, (1 << (m - 1)) - 1, (1 << (n - 1)) - 1)
    return result


def formula(k, limit):
    # h[n] counts two independent half boards. v[n] counts primitive pairs.
    a, h, v = [1], [1], [0]
    for n in range(1, limit + 1):
        a.append(a[n - 1] + (a[n - k] if n >= k else 0))
        h.append(a[n] ** 2)
        v.append(h[n] - sum(v[i] * h[n - i] for i in range(1, n)))

    size = 1 << (k + 1)
    exact = []
    for mask in range(size):
        ends = (mask & (1 | (1 << k))).bit_count()
        mid = mask.bit_count() - ends
        p = v.copy() if ends == 2 else [0] * (limit + 1)
        if ends < 2 and k <= limit:
            p[k] = 1
        for j in range(1, limit // k + 1):
            p[j * k] += (mid if ends == 2 else mid + ends) * comb(j + k - 3, k - 2)
        counts = Counter()
        power = {0: 1}
        for faults in range(limit):
            nxt = Counter()
            for w, c in power.items():
                for d in range(1, limit - w + 1):
                    if p[d]:
                        nxt[w + d] += c * p[d]
            for n, count in nxt.items():
                counts[n, faults] = count
            power = nxt
            if not power:
                break
        exact.append(counts)

    for i in range(k + 1):
        for mask in range(size):
            if mask & (1 << i):
                exact[mask].subtract(exact[mask ^ (1 << i)])

    answer = [Counter() for _ in range(limit + 1)]
    for mask, counts in enumerate(exact):
        rows = (1 << (2 * k - 1)) - 1
        for i in range(k + 1):
            if mask & (1 << i):
                rows &= ~(((1 << (k - 1)) - 1) << i)
        for (n, faults), count in counts.items():
            if count < 0:
                raise ArithmeticError((mask, n, faults))
            if count:
                answer[n][rows, faults] += count
    return answer


if __name__ == "__main__":
    for k, limit in [(2, 12), (3, 12), (4, 12), (5, 15), (6, 18), (7, 21), (8, 24)]:
        predicted = formula(k, limit)
        total = 0
        for n in range(1, limit + 1):
            actual = direct(k, n)
            if actual != predicted[n]:
                raise AssertionError((k, n, actual - predicted[n], predicted[n] - actual))
            total += sum(actual.values())
            for f in range(n):
                if n <= k + f:
                    expected = (f + 1) * (k - 1) if f and n == k + f else 0
                    if actual[0, f] != expected:
                        raise AssertionError((k, n, f))
            if k == 3 and n == 4:
                print("6 x 4:", sorted(actual.items()))
        print(f"k={k}, widths 1..{limit}: {total} tilings OK")
