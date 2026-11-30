"""Independent check using strings and literal prefix reversals (Python 3)."""
from collections import Counter, deque
from itertools import combinations
from math import comb


def shortest_flips(start, target):
    if Counter(start) != Counter(target):
        raise ValueError("the two multisets differ")
    previous = {start: (None, 0)}
    queue = deque([start])
    while queue:
        word = queue.popleft()
        if word == target:
            break
        for k in range(2, len(word) + 1):
            neighbor = word[:k][::-1] + word[k:]
            if neighbor not in previous:
                previous[neighbor] = (word, k)
                queue.append(neighbor)
    moves = []
    word = target
    while word != start:
        word, k = previous[word]
        moves.append(k)
    moves.reverse()
    word = start
    for k in moves:
        word = word[:k][::-1] + word[k:]
    if word != target:
        raise RuntimeError("path replay failed")
    return moves


def verify_small():
    profiles = pairs = 0
    for n in range(3, 8):
        for a in range(1, n - 1):
            for b in range(1, min(a, n - a - 1) + 1):
                c = n - a - b
                if c > b:
                    continue
                # Obtain the graph by placing the A's and B's in all positions.
                words = []
                for first in combinations(range(n), a):
                    free = sorted(set(range(n)).difference(first))
                    for second in combinations(free, b):
                        words.append("".join("A" if i in first else
                                             "B" if i in second else "C"
                                             for i in range(n)))
                if len(set(words)) != comb(n, a) * comb(n - a, b):
                    raise RuntimeError("wrong number of vertices")
                edges = {w: {w[:k][::-1] + w[k:] for k in range(2, n + 1)}
                         for w in words}
                diameter = 0
                for start in words:
                    seen = {start}
                    frontier = {start}
                    depth = 0
                    while len(seen) < len(words):
                        frontier = {u for w in frontier for u in edges[w]} - seen
                        if not frontier:
                            raise RuntimeError("disconnected graph")
                        seen.update(frontier)
                        depth += 1
                    diameter = max(diameter, depth)
                if a > n // 2 and diameter != 2 * (n - a):
                    raise RuntimeError("strict-majority formula failed")
                if n >= 4 and diameter > n - 1:
                    raise RuntimeError("ternary upper bound failed")
                profiles += 1
                pairs += comb(len(words), 2)
    print(f"small check: {profiles} profiles, {pairs} unordered pairs")


if __name__ == "__main__":
    verify_small()
    examples = [("AAAABC", "AABACA", 4)]
    for length in (14, 15, 16):
        start = ("2" + "01" * (length // 2) if length % 2 else
                 "01" + "21" * (length // 2 - 1))
        examples.append((start, "".join(sorted(start)), length - 1))
    for start, target, expected in examples:
        moves = shortest_flips(start, target)
        if len(moves) != expected:
            raise RuntimeError((start, target, expected, moves))
        print(f"{start} -> {target} | distance {len(moves)} | lengths {moves}")
