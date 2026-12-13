"""Audit small overlap patterns in ClawFree.md with the standard library.

This is not a graph enumeration. The test only uses constraints necessary
for a local configuration in the proposed graph.
"""

from collections import Counter
from itertools import combinations, product


def forbidden(n):
    k = (2 * n - 1).bit_length()
    return 2 * n <= 2**k <= 3 * n


def tree_path(v):
    # Heap numbering for one branch. A separate pair of bits encodes
    # the branch index, so the three branches all share only vertex 0.
    while v:
        yield v
        v = (v & ~63) + ((v & 63) // 2) if v & 63 > 1 else 0


def audit(branches, lengths):
    # Use integer masks to represent the union of each pair of root
    # paths. A tree edge is named by its deeper endpoint.
    edges = []
    for i, j in combinations(range(branches), 2):
        for a, b in product((2, 4, 5), repeat=2):
            if abs(a - b) > 1 or a + b + 1 not in lengths:
                continue
            for u, v in product(range(2**(a-1), 2**a), range(2**(b-1), 2**b)):
                x, y = 64*i + u, 64*j + v
                tree = sum(1 << z for w in (x, y) for z in tree_path(w))
                assert tree.bit_count() == a + b
                edges.append((x, y, tree))

    def cubic(values):
        deg = Counter()
        used = set()
        for x, y, _ in values:
            deg[x] += 1
            deg[y] += 1
            for v in (x, y):
                path = list(tree_path(v)) + [0]
                for z, w in zip(path, path[1:]):
                    if z not in used:
                        used.add(z)
                        deg[z] += 1
                        deg[w] += 1
        return max(deg.values()) <= 3

    pairs = [set() for _ in edges]
    for i, j in combinations(range(len(edges)), 2):
        a, b = edges[i], edges[j]
        size = (a[2] ^ b[2]).bit_count() + 2
        if not forbidden(size) and cubic([a, b]):
            pairs[i].add(j)
    triple_count = 0
    survivors = Counter()
    for i, later in enumerate(pairs):
        for j in later:
            for k in later & pairs[j]:
                triple = [edges[i], edges[j], edges[k]]
                if not cubic(triple):
                    continue
                triple_count += 1
                size = (triple[0][2] ^ triple[1][2] ^ triple[2][2]).bit_count() + 3
                if size <= 16 and size not in (5, 9, 10, 14, 15):
                    continue
                signature = tuple(sorted(t.bit_count() + 1 for _, _, t in triple))
                survivors[signature] += 1
    print(f"{branches} branches, {len(edges)} chords, {sum(map(len,pairs))} pairs, "
          f"{triple_count} triples before the final weight test, {dict(survivors)} after")
    return survivors


def audit_links():
    '''Enumerate local obstructions with two links on a pentagon.'''
    def cycle_lengths(paths):
        adj = {}
        for path in paths:
            for x, y in zip(path, path[1:]):
                adj.setdefault(x, set()).add(y)
                adj.setdefault(y, set()).add(x)
        assert all(len(s) <= 3 for s in adj.values())

        def visit(walk):
            for y in adj[walk[-1]]:
                if y == walk[0] and len(walk) >= 3:
                    yield len(walk)
                if y > walk[0] and y not in walk:
                    yield from visit(walk + [y])

        return {size for x in adj for size in visit([x])}

    rim = [0, 1, 2, 3, 4, 0]
    diagonals = [(i, (i+2) % 5) for i in range(5)]
    tests = 0
    for (a, b), (c, d) in combinations(diagonals, 2):
        paths = [rim, [a, 5, 6, 7, 8, 9, 10, b]]
        if len({a, b, c, d}) == 4:
            paths.append([c, 11, 12, 13, 14, 15, 16, d])
            assert 16 in cycle_lengths(paths)
            tests += 1
    assert tests == 5

    # Links from 0 to 2 share their two outermost edges.
    base = [rim, [0, 5, 6, 7, 8, 9, 10, 2], [5, 11, 12, 13, 14, 10]]
    assert not any(forbidden(n) for n in cycle_lengths(base))
    # A ten at 5 uses both children, possibly also either next arm edge.
    for i, j in product((0, 1), repeat=2):
        a = 7 if i else 6
        b = 12 if j else 11
        extra = [a, *range(15, 15 + 7-i-j), b]
        sizes = cycle_lengths([*base, extra])
        assert (15 if i or j else 16) in sizes
    print("All five disjoint diagonal pairs and four double-link cases agree.")


def main():
    allowed = [n for n in range(3, 17) if not forbidden(n)]
    assert allowed == [5, 9, 10]
    cross = [(l, a) for l in range(2, 15) for a in (1, 2)
             if not forbidden(l + a) and not forbidden(l + 5 - a)]
    assert cross == [(7, 2)]
    # The audit also allows one fundamental pentagon.
    assert set(audit(2, (5, 9, 10))) == {(5, 9, 9), (5, 10, 10), (9, 10, 10)}
    assert not audit(3, (9,))
    audit_links()
    print("Allowed lengths through 16 and all short crossings agree.")


if __name__ == "__main__":
    main()
