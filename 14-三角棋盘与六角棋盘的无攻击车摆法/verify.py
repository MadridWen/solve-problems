"""Cross-check OEIS A350191(3n-2) against A309260(n), using Python 3."""
from itertools import permutations


def placements(board, target):
    """Enumerate by rows; allow any row to be skipped on either board."""
    rows = {}
    for x, y, z in sorted(board):
        rows.setdefault(x, []).append((x, y, z))
    rows = list(rows.values())
    chosen = []
    solutions = set()

    def visit(row, used_y, used_z):
        if len(chosen) == target:
            solutions.add(frozenset(chosen))
            return
        if len(rows) - row < target - len(chosen):
            return
        visit(row + 1, used_y, used_z)
        for cell in rows[row]:
            _, y, z = cell
            if used_y & (1 << y) or used_z & (1 << z):
                continue
            chosen.append(cell)
            visit(row + 1, used_y | (1 << y), used_z | (1 << z))
            chosen.pop()

    visit(0, 0, 0)
    return solutions


def count_orbits(solutions, radius, include_half_turn):
    remaining = solutions.copy()
    count = 0
    while remaining:
        representative = next(iter(remaining))
        orbit = set()
        for order in permutations(range(3)):
            permuted = frozenset(tuple(p[i] for i in order) for p in representative)
            orbit.add(permuted)
            if include_half_turn:
                orbit.add(frozenset(tuple(2 * radius - t for t in p) for p in permuted))
        if not orbit <= remaining:
            raise AssertionError("The orbit contains an absent or previously counted placement")
        remaining.difference_update(orbit)
        count += 1
    return count


def main():
    print("n   triangle side   rooks   raw placements   grid orbits   triangle-only orbits")
    for n, expected in enumerate((1, 1, 1, 5, 29), 1):
        r = n - 1
        triangle = {(x, y, 3*r - x - y)
                    for x in range(3*r + 1) for y in range(3*r - x + 1)}
        hexagon = {(x + r, y + r, r - x - y)
                   for x in range(-r, r + 1) for y in range(-r, r + 1)
                   if abs(x + y) <= r}
        rooks = 2*r + 1
        tri = placements(triangle, rooks)
        hexa = placements(hexagon, rooks)
        if not tri or tri != hexa or placements(triangle, rooks + 1):
            raise AssertionError(f"Placement sets or maximum disagree at n={n}")
        full_count = count_orbits(tri, r, True)
        board_count = count_orbits(tri, r, False)
        if full_count != expected:
            raise AssertionError(f"OEIS count differs at n={n}")
        print(f"{n:1} {3*r+1:15} {rooks:7} {len(tri):16} {full_count:13} {board_count:22}")


if __name__ == "__main__":
    main()
