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
        for a, b in product((4, 5), repeat=2):
            if a + b + 1 not in lengths:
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


def main():
    allowed = [n for n in range(3, 17) if not forbidden(n)]
    assert allowed == [5, 9, 10]
    cross = [(l, a) for l in range(2, 15) for a in (1, 2)
             if not forbidden(l + a) and not forbidden(l + 5 - a)]
    assert cross == [(7, 2)]
    # For 2 branch trees the only possible triple has one 9 and two 10s.
    assert set(audit(2, (9, 10))) <= {(9, 10, 10)}
    assert not audit(3, (9,))
    print("Allowed lengths through 16 and all short crossings agree.")


if __name__ == "__main__":
    main()
