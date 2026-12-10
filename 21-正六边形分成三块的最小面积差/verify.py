"""Exact two-cut census for Roldán's Conjecture 6.3. Python 3, standard library."""
from argparse import ArgumentParser
from functools import lru_cache
from math import isqrt


def coordinate(point, axis):
    u, v = point
    return (u, v, -u - v)[axis]


def twice_coordinate_area(polygon):
    # One unit triangle has doubled coordinate area 1.
    return abs(sum(u * y - v * x for (u, v), (x, y) in
                   zip(polygon, polygon[1:] + polygon[:1])))


def split(polygon, axis, height):
    """Clip in cyclic order. Edges parallel to a lattice axis meet integer levels integrally."""
    sides = ([], [])
    for a, b in zip(polygon, polygon[1:] + polygon[:1]):
        s = coordinate(a, axis) - height
        t = coordinate(b, axis) - height
        if s <= 0:
            sides[0].append(a)
        if s >= 0:
            sides[1].append(a)
        if s * t < 0:
            numerators = tuple(s * (v - u) for u, v in zip(a, b))
            assert all(k % (s - t) == 0 for k in numerators)
            crossing = tuple(u + k // (s - t) for u, k in zip(a, numerators))
            for side in sides:
                side.append(crossing)
    return tuple(tuple(side) for side in sides)


def cuts(polygon):
    for axis in range(3):
        heights = [coordinate(p, axis) for p in polygon]
        for height in range(min(heights) + 1, max(heights)):
            yield split(polygon, axis, height)


@lru_cache(maxsize=10000)
def shape(polygon):
    """Canonical vertex set under translations and all twelve triangular-grid symmetries."""
    variants = []
    points = polygon
    for _ in range(6):
        for transformed in (points, tuple((v, u) for u, v in points)):
            ordered = sorted(transformed)
            x, y = ordered[0]
            variants.append(tuple((u - x, v - y) for u, v in ordered))
        points = tuple((-v, u + v) for u, v in points)
    return min(variants)


def exhaustive(n):
    hexagon = ((n, 0), (0, n), (-n, n), (-n, 0), (0, -n), (n, -n))
    best = 6 * n * n
    for left, right in cuts(hexagon):
        for cap, remainder in ((left, right), (right, left)):
            cap_area = twice_coordinate_area(cap)
            for first, second in cuts(remainder):
                pieces = (cap, first, second)
                areas = (cap_area, twice_coordinate_area(first), twice_coordinate_area(second))
                assert sum(areas) == 6 * n * n and min(areas) > 0
                gap = max(areas) - min(areas)
                if gap < best and all(areas[i] != areas[j] or shape(pieces[i]) != shape(pieces[j])
                                      for i, j in ((0, 1), (0, 2), (1, 2))):
                    best = gap
    return best


def proposed(n):
    low = isqrt(3 * n * n)
    high = low + 1
    options = []
    for x in (low, high):
        if x == 2 * n:
            continue
        e = x * x - 3 * n * n
        residue = (x - n) % 4
        imbalance = (3 * n - x) * min(residue, 4 - residue)
        options.append(max(imbalance, (3 * abs(e) + imbalance) // 2))
    if high < 2 * n:
        a, b = low * low - n * n, high * high - n * n
        areas = (a, b, 6 * n * n - a - b)
        options.append(max(areas) - min(areas))
    return min(options)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=16)
    limit = parser.parse_args().max_n
    if limit < 2:
        parser.error("--max-n must be at least 2")
    for n in range(2, limit + 1):
        value = exhaustive(n)
        assert value == proposed(n), (n, value, proposed(n))
        # Published Proposition 4.6 bounds every admissible Y-partition for n >= 3.
        assert n == 2 or value < 12 * n - 5
        print(f"{n:2}  {value}")
