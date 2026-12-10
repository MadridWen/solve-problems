"""Finite certificates for Node-Kayles on trees with a growing path."""
from functools import cache, reduce
from itertools import combinations_with_replacement, product
from operator import xor


def nim_sum(values):
    return reduce(xor, values, 0)


def mex(values):
    i = 0
    while i in values:
        i += 1
    return i


def core(fanouts):
    tree = ()
    for fanout in reversed(fanouts):
        tree = (tree,) * fanout
    return tree


@cache
def moves(tree):
    """(handle vertices lost, surviving rooted component, detached forest)."""
    parent = []
    children = []

    def insert(subtree, previous):
        vertex = len(parent)
        parent.append(previous)
        children.append([])
        for child in subtree:
            children[vertex].append(insert(child, vertex))
        return vertex

    insert(tree, -1)
    options = set()
    for v, adjacent in enumerate(children):
        deleted = {v, *adjacent}
        if parent[v] >= 0:
            deleted.add(parent[v])

        def recover(i):
            return tuple(sorted(recover(j) for j in children[i] if j not in deleted))

        kept = None if 0 in deleted else recover(0)
        pieces = tuple(sorted(recover(i) for i in range(1, len(parent))
                              if i not in deleted and parent[i] in deleted))
        options.add((int(v == 0), kept, pieces))
    return options


@cache
def ordinary(tree):
    return mex({nim_sum(ordinary(t) for t in pieces)
                ^ (0 if kept is None else ordinary(kept))
                for _, kept, pieces in moves(tree)})


def reachable(roots):
    seen = set()

    def add(tree):
        if tree in seen:
            return
        for _, kept, _ in moves(tree):
            if kept is not None:
                add(kept)
        seen.add(tree)

    for tree in roots:
        add(tree)
    return seen


@cache
def size(tree):
    return 1 + sum(map(size, tree))



def path_values(limit):
    path = [0]
    for n in range(1, limit + 1):
        path.append(mex({path[max(0, i - 2)] ^ path[max(0, n - i - 1)]
                         for i in range(1, n + 1)}))
    return path


def rows_for(states, path):
    # This equality is checked within the finite table before using it to
    # group interior moves. It makes no assumption about uncomputed values.
    path_start = 52
    check(all(path[u] == path[u - PERIOD]
              for u in range(path_start + PERIOD, len(path))), 'path compression')
    rows = {}
    for tree in sorted(states, key=size):
        row = []
        options = [(lost, kept, nim_sum(map(ordinary, pieces)))
                   for lost, kept, pieces in moves(tree)]
        child_sum = nim_sum(map(ordinary, tree))
        long_options = [set() for _ in range(PERIOD)]
        for h in range(len(path)):
            values = {out ^ (path[max(0, h - lost)] if kept is None else rows[kept][h])
                      for lost, kept, out in options}
            if h:
                values.add(child_sum ^ path[max(0, h - 2)])
            if h >= 2:
                values.add(row[h - 2])
                # Interior split into attached length t and detached length u,
                # t + u = h - 3. Evaluate short u individually.
                values.update(row[h - 3 - u] ^ path[u]
                              for u in range(min(path_start, h - 2)))
                t = h - 3 - path_start
                if t >= 0:
                    # This t is eligible now and for all future h. For each
                    # residue of future length, store its option exactly once.
                    for delta in range(PERIOD):
                        long_options[(h + delta) % PERIOD].add(row[t] ^ path[path_start + delta])
                    values.update(long_options[h % PERIOD])
            row.append(mex(values))
        rows[tree] = row
    return rows



PERIOD = 34
COMMON_START = 500
# Songsuwan's Theorem 3.1 needs the last new index COMMON_START + 121.
LIMIT = COMMON_START + 121
EXPECTED = {
    (1, 1, 1): (47, 308),
    (1, 1, 2): (47, 186),
    (1, 2, 1): (296, 310),
    (1, 2, 2): (228, 310),
    (2, 1, 1): (102, 311),
    (2, 1, 2): (102, 164),
    (2, 2, 1): (134, 112),
    (2, 2, 2): (134, 166),
}


def direct(tree, handle):
    """Independent adjacency-mask recursion, retaining all live vertices."""
    edges = []

    def insert(branch, parent):
        node = len(edges)
        edges.append(1 << node)
        if parent is not None:
            edges[parent] |= 1 << node
            edges[node] |= 1 << parent
        for child in branch:
            insert(child, node)
        return node

    parent = insert(tree, None)
    for _ in range(handle):
        parent = insert((), parent)

    @cache
    def value(mask):
        return mex({value(mask & ~adjacent) for i, adjacent in enumerate(edges)
                    if mask & (1 << i)})

    return value((1 << len(edges)) - 1)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    roots = {f: core(f) for f in product((1, 2), repeat=4)}
    regular_states = reachable(roots.values())
    check(len(regular_states) == 122, 'regular-family closure')

    states = {()}
    for _ in range(4):
        states = ({()} | {(child,) for child in states} |
                  set(combinations_with_replacement(sorted(states), 2)))
    check(len(states) == 2278 and regular_states <= states, 'binary-tree enumeration')
    path = path_values(LIMIT)
    rows = rows_for(states, path)

    checks = 0
    for tree, row in rows.items():
        for h in range(COMMON_START + PERIOD, LIMIT + 1):
            check(row[h] == row[h - PERIOD], (tree, h))
            checks += 1
        block = row[COMMON_START:COMMON_START + PERIOD]
        for k in (1, 2, 17):
            check(any(block[i] != block[(i + k) % PERIOD] for i in range(PERIOD)),
                  (tree, 'proper period', k))
    n_sequences = len({tuple(row[:COMMON_START + PERIOD]) for row in rows.values()})
    check(n_sequences == 1956, 'sequence count')
    print(f'{len(states)} binary rooted trees; {checks} period-window comparisons passed')
    print(f'{n_sequences} distinct complete sequences, all of least eventual period 34')

    leaf = ()
    fork = (leaf, leaf)
    branch = (leaf, fork)
    witness = tuple(sorted(((branch, branch), (((leaf,),),))))
    check((rows[witness][499], rows[witness][533]) == (2, 6), 'sharp common start')
    print('sharp common start 500: witness values at 499 and 533 are 2 and 6')

    direct_checks = 0
    for tree in regular_states:
        row = rows[tree]
        for h in range(14 - size(tree)):
            check(row[h] == direct(tree, h), (tree, h, 'direct evaluation'))
            direct_checks += 1
    print(f'{direct_checks} independent whole-graph checks (at most 13 vertices)')

    for f, tree in roots.items():
        row = rows[tree]
        start = 1 + max((h for h in range(COMMON_START) if row[h] != row[h + PERIOD]),
                        default=-1)
        check(start == EXPECTED[f[:3]][f[3]-1], (f, start))
        print(f'{f}: least period 34, first index {start}, '
              f'preceding mismatch {row[start-1]} != {row[start-1+PERIOD]}')


if __name__ == '__main__':
    main()
