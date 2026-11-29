#!/usr/bin/env python3
"""Find and verify shortest subset-avoiding words for the class in proof.md."""

import argparse
from collections import deque
from heapq import heapify, heappop, heappush
from itertools import combinations
from math import gcd
import random


def earliest_deletions(n, moves, forbidden):
    """Return (rotation count, letter index) for each deletion, in backward order."""
    times = [None if state in forbidden else 0 for state in range(n)]
    letters = [None] * n
    queue = [(0, state) for state in range(n) if times[state] == 0]
    heapify(queue)
    deletions = []

    while queue:
        time, destination = heappop(queue)
        if times[destination] != time:
            continue
        if destination in forbidden:
            deletions.append((time, letters[destination]))

        for letter, (source, target) in enumerate(moves, start=1):
            predecessor = (destination + source - target) % n
            phase = (predecessor - source) % n
            next_time = time + (phase - time) % n
            old_time = times[predecessor]
            if old_time is None or next_time < old_time:
                times[predecessor] = next_time
                letters[predecessor] = letter
                heappush(queue, (next_time, predecessor))

    return deletions if len(deletions) == len(forbidden) else None


def shortest_avoiding_word(n, moves, forbidden):
    """Return a tuple of letter indices (0 = a), or None if avoidance is impossible."""
    deletions = earliest_deletions(n, moves, set(forbidden))
    if deletions is None:
        return None

    backward = []
    rotations = 0
    for time, letter in deletions:
        backward.extend([0] * (time - rotations))
        backward.append(letter)
        rotations = time
    return tuple(reversed(backward))


def scan_phases(n, moves, forbidden):
    """Independently implement the phase-by-phase deletion rule."""
    remaining = set(forbidden)
    backward = []
    phase = 0
    phases_without_deletion = 0

    while remaining and phases_without_deletion < n:
        before = len(remaining)
        shifted = [
            ((source + phase) % n, (destination + phase) % n)
            for source, destination in moves
        ]
        # Deleting a destination may make another deletion possible at this phase.
        while True:
            for letter, (source, destination) in enumerate(shifted, start=1):
                if source in remaining and destination not in remaining:
                    remaining.remove(source)
                    backward.append(letter)
                    break
            else:
                break

        if not remaining:
            break
        if len(remaining) == before:
            phases_without_deletion += 1
        else:
            phases_without_deletion = 0
        backward.append(0)
        phase = (phase + 1) % n

    return None if remaining else tuple(reversed(backward))


def transition_tables(n, moves):
    """Build ordinary DFA transitions for forward simulation and independent BFS."""
    rotation = tuple((state + 1) % n for state in range(n))
    elementary = [
        tuple(destination if state == source else state for state in range(n))
        for source, destination in moves
    ]
    return [rotation, *elementary]


def final_image(n, tables, word):
    image = set(range(n))
    for letter in word:
        image = {tables[letter][state] for state in image}
    return image


def bfs_optima(n, tables):
    """Find avoidance lengths for every target by forward BFS on image sets."""
    full = (1 << n) - 1
    optimum = [None] * (1 << n)
    distance = {full: 0}
    queue = deque([full])

    while queue:
        image = queue.popleft()
        depth = distance[image]
        outside = full ^ image
        target = outside
        while True:
            if optimum[target] is None:
                optimum[target] = depth
            if target == 0:
                break
            target = (target - 1) & outside

        for table in tables:
            next_image = 0
            for state, destination in enumerate(table):
                if image & (1 << state):
                    next_image |= 1 << destination
            if next_image not in distance:
                distance[next_image] = depth + 1
                queue.append(next_image)

    return optimum


def single_merge_length(n, move, forbidden):
    """Evaluate the closed form for a single elementary letter."""
    source, destination = move
    step = (destination - source) % n
    last = 0

    for state in forbidden:
        tail = state
        edges = 0
        while (tail + step) % n in forbidden:
            tail = (tail + step) % n
            edges += 1
            if tail == state:
                return None
        last = max(last, (tail - source) % n + edges * (n - step))

    return len(forbidden) + last


def check_instance(n, moves):
    tables = transition_tables(n, moves)
    optimum = bfs_optima(n, tables)
    divisor = gcd(n, *(destination - source for source, destination in moves))
    states = set(range(n))
    classes = [set(range(residue, n, divisor)) for residue in range(divisor)]

    for mask, expected in enumerate(optimum):
        forbidden = {state for state in states if mask & (1 << state)}
        case = (n, moves, forbidden)
        word = shortest_avoiding_word(n, moves, forbidden)
        actual = None if word is None else len(word)

        if actual != expected:
            raise AssertionError((case, "BFS length", expected, actual))
        scanned = scan_phases(n, moves, forbidden)
        scanned_length = None if scanned is None else len(scanned)
        if scanned_length != expected:
            raise AssertionError((case, "phase scanner length", expected, scanned_length))
        if (word is not None) != all(not group <= forbidden for group in classes):
            raise AssertionError((case, "residue-class criterion"))
        if word is not None:
            image = final_image(n, tables, word)
            if image != states - forbidden:
                raise AssertionError((case, "wrong final image", word, image))
            if final_image(n, tables, scanned) != image:
                raise AssertionError((case, "phase scanner reaches a different image"))
            if actual > n * len(forbidden):
                raise AssertionError((case, "kn bound", actual))
            if sum(letter != 0 for letter in word) != len(forbidden):
                raise AssertionError((case, "incorrect number of elementary letters"))
        if len(moves) == 1 and single_merge_length(n, moves[0], forbidden) != expected:
            raise AssertionError((case, "single-letter formula", expected))

    return len(optimum)


def verify():
    random_source = random.Random(20261129)
    machines = 0
    targets = 0

    for n in range(2, 9):
        available = [(i, j) for i in range(n) for j in range(n) if i != j]
        if n <= 4:
            alphabets = [
                alphabet
                for size in range(len(available) + 1)
                for alphabet in combinations(available, size)
            ]
        else:
            alphabets = [(move,) for move in available]
            alphabets.extend(
                tuple(random_source.sample(available, random_source.randint(0, 8)))
                for _ in range(30)
            )
        for moves in alphabets:
            targets += check_instance(n, moves)
            machines += 1

    tight_cases = 0
    for n in range(2, 31):
        moves = [(0, 1)]
        tables = transition_tables(n, moves)
        for k in range(1, n):
            forbidden = set(range(n - k, n))
            word = shortest_avoiding_word(n, moves, forbidden)
            if word is None or len(word) != n * k or final_image(n, tables, word) & forbidden:
                raise AssertionError((n, k, "tight example"))
            tight_cases += 1

    print(f"Forward BFS: {machines} automaton instances, {targets} targets passed")
    print(f"Tight Černý examples: {tight_cases} targets passed")


def parse_move(text):
    try:
        source, destination = map(int, text.split(":"))
    except ValueError as error:
        raise argparse.ArgumentTypeError("use FROM:TO, for example 0:1") from error
    return source, destination


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("verify", help="cross-check the proof results with forward BFS")
    solve = commands.add_parser("solve", help="construct one shortest avoiding word")
    solve.add_argument("n", type=int)
    solve.add_argument("--move", type=parse_move, action="append", default=[])
    solve.add_argument("--avoid", type=int, nargs="*", default=[])
    args = parser.parse_args()

    if args.command == "verify":
        verify()
        return

    states = range(args.n)
    if args.n < 2:
        solve.error("n must be at least 2")
    if any(i not in states or j not in states or i == j for i, j in args.move):
        solve.error("each move must use distinct states between 0 and n-1")
    if any(state not in states for state in args.avoid):
        solve.error("each forbidden state must be between 0 and n-1")

    word = shortest_avoiding_word(args.n, args.move, args.avoid)
    if word is None:
        print("No avoiding word exists.")
        return

    tables = transition_tables(args.n, args.move)
    letters = ["a", *(f"b{i}" for i in range(1, len(tables)))]
    print("length:", len(word))
    print("word:", " ".join(letters[letter] for letter in word) or "ε")
    print("final image:", sorted(final_image(args.n, tables, word)))


if __name__ == "__main__":
    main()
