"""Prove the rational identities and check them against geometric enumeration."""
from collections import Counter

import sympy as sp


def coefficient(f, x, degree):
    return sp.diff(f, x, degree).subs(x, 0) / sp.factorial(degree)


def rational_identities(z):
    u = sp.Symbol("u")
    a, b = z**2, z**3
    denom = (1 - a*u)*(1 - b*u**2) - a*b
    end_a = a*(1 - b*u**2 + b)/denom
    end_b = b*(1 - a*u + a)/denom
    words = 1 + end_a + end_b
    doubled = {z: z**2, u: u**2}
    pal = (1 + a + b
           + end_a.xreplace(doubled)*(u + a*u**2 + b)
           + end_b.xreplace(doubled)*(u**2 + a + b*u**4))
    orbits = (words + pal)/2 - z**6*u**2

    total = (1/(1-a-b) + (1+a+b)/(1-a**2-b**2))/2 - z**6
    d = 1 - z**5
    e = 1 + z**5
    one_word = z**4*(1+z)**2*(z**2-z+1)**2 / d**2
    two_word = z**6*(2+2*z**2+2*z**3+z**4-z**5+z**6-2*z**7-z**9) / d**3
    one_orbit = z**4 + z**7*(1+z**2+z**3+z**5+z**7-z**12) / (e*d**2)
    two_orbit = z**6 + z**8*(
        1+z+z**2+3*z**3+z**4+z**6-z**7-z**10-4*z**13+2*z**18
    ) / (e*d**3)

    comparisons = (
        (orbits.subs(u, 1), total),
        (coefficient(words, u, 1), one_word),
        (coefficient(words, u, 2), two_word),
        (coefficient(orbits, u, 1), one_orbit),
        (coefficient(orbits, u, 2), two_orbit),
    )
    for derived, proposed in comparisons:
        assert sp.cancel(derived - proposed) == 0
    return [total, one_word, two_word, one_orbit, two_orbit]


def coordinates_key(tiles, width):
    """Canonical positions of the tile rectangles under board isometries."""
    variants = []
    for swap in ([False, True] if width == 6 else [False]):
        for flip_x in (False, True):
            for flip_y in (False, True):
                variant = []
                for x, y, w, h in tiles:
                    if swap:
                        x, y, w, h = y, x, h, w
                    variant.append((width-x-w if flip_x else x,
                                    6-y-h if flip_y else y, w, h))
                variants.append(tuple(sorted(variant)))
    return min(variants)


def count_geometrically(width):
    board = [-1] * (6*width)
    tiles = []
    oriented, orbits = Counter(), Counter()
    seen = set()

    def visit():
        try:
            first = board.index(-1)
        except ValueError:
            crossings = 0
            for y in range(5):
                for x in range(width-1):
                    p = y*width+x
                    neighbors = (board[p], board[p+1], board[p+width], board[p+width+1])
                    crossings += len(set(neighbors)) == 4
            oriented[crossings] += 1
            key = coordinates_key(tiles, width)
            if key not in seen:
                seen.add(key)
                orbits[crossings] += 1
            return
        y, x = divmod(first, width)
        for w, h in ((2, 3), (3, 2)):
            if x+w > width or y+h > 6:
                continue
            cells = [j*width+i for j in range(y, y+h) for i in range(x, x+w)]
            if any(board[p] != -1 for p in cells):
                continue
            for p in cells:
                board[p] = len(tiles)
            tiles.append((x, y, w, h))
            visit()
            tiles.pop()
            for p in cells:
                board[p] = -1

    visit()
    return sum(orbits.values()), oriented[1], oriented[2], orbits[1], orbits[2]


def main():
    limit = 24
    z = sp.Symbol("z")
    formulas = rational_identities(z)
    series = [sp.series(f, z, 0, limit+1).removeO().expand() for f in formulas]
    for n in range(limit+1):
        expected = tuple(s.coeff(z, n) for s in series)
        assert count_geometrically(n) == expected, n
    print(f"5 rational identities verified. Geometric counts agree for widths 0..{limit}.")


if __name__ == "__main__":
    main()
