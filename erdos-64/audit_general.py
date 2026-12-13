"""Direct simple-cycle tests for the edge-avoidance theorem and its limits."""

from collections import Counter
from itertools import combinations


def edges(n):
    return list(combinations(range(n), 2))


def cycles(n, pairs, cap):
    """Emit each simple cycle once at its least vertex, in one orientation."""
    adj = [set() for _ in range(n)]
    for i, j in pairs:
        adj[i].add(j)
        adj[j].add(i)

    def visit(path):
        start, u = path[0], path[-1]
        if len(path) >= 3 and start in adj[u] and path[1] < u:
            yield path
        if len(path) < cap:
            for v in adj[u]:
                if v > start and v not in path:
                    yield from visit(path + (v,))

    for v in range(n):
        yield from visit((v,))


def edge_set(path):
    return frozenset(tuple(sorted(p)) for p in zip(path, path[1:] + path[:1]))


def odd(n):
    while n % 2 == 0:
        n //= 2
    return n


def incomparable(a, b):
    return odd(a) % odd(b) != 0 and odd(b) % odd(a) != 0


def small_graphs():
    """Generate edge-disjoint unions by adding simple cycles, without parity tests."""
    for n in range(4, 7):
        all_edges = edges(n)
        masks = {uv: 1 << i for i, uv in enumerate(all_edges)}
        rings = [sum(masks[e] for e in edge_set(c)) for c in cycles(n, all_edges, n)]
        stars = [sum(mask for uv, mask in masks.items() if v in uv) for v in range(n)]
        graphs = tests = 0
        for g in range(1 << len(all_edges)):
            if any((g & star).bit_count() < 3 for star in stars):
                continue
            graphs += 1
            s = g.bit_count() - n
            p = 1 << (s.bit_length() - 1)
            unions = {0}
            for c in rings:
                if c & g == c:
                    unions.update({u | c for u in unions if u & c == 0})
            candidates = [u for u in unions if u.bit_count() in (p, 2*p)]
            for star in stars:
                choices = [i for i in masks.values() if i & g & star]
                # Surviving the maximal prescribed sets suffices for all their subsets.
                for prescribed in combinations(choices, min(len(choices), s-p+1)):
                    forbid = sum(prescribed)
                    assert any(u & forbid == 0 for u in candidates)
                    tests += 1
            if n == 4:
                assert not any(u & 3 == 0 for u in candidates)
        print(f"order {n}, {graphs} graphs, {tests} maximal prescribed sets")


def example():
    # A cubic graph selected with the induced-prefix generator. Independently
    # verify all required properties directly on the following labelled edges.
    pairs = [
        (0, 1), (0, 2), (0, 3), (1, 3), (1, 4), (2, 5),
        (2, 6), (3, 7), (4, 8), (4, 9), (5, 10), (5, 11),
        (6, 12), (6, 13), (7, 13), (7, 14), (8, 9), (8, 15),
        (9, 16), (10, 11), (10, 17), (11, 12), (12, 18), (13, 19),
        (14, 20), (14, 21), (15, 17), (15, 22), (16, 18), (16, 23),
        (17, 22), (18, 23), (19, 20), (19, 23), (20, 21), (21, 22),
    ]
    n = 24
    assert len(set(pairs)) == len(pairs) == 36
    assert all(0 <= u < v < n for u, v in pairs)
    assert Counter(x for pair in pairs for x in pair) == {i: 3 for i in range(n)}
    reached = {0}
    for _ in range(n):
        for u, v in pairs:
            if u in reached or v in reached:
                reached.update((u, v))
    assert len(reached) == n
    rings = list(cycles(n, pairs, 16))
    counts = Counter(map(len, rings))
    assert not counts[4] and not counts[8] and counts[16] > 0
    # Two vertex-disjoint cycles, incomparable odd parts and total length 16.
    pack = [set(c) | set(d) for c in rings for d in rings
            if len(c) < len(d) and len(c) + len(d) == 16
            and incomparable(len(c), len(d)) and set(c).isdisjoint(d)]
    minimum = min(sum(x not in w for w in pack) for x in range(n))
    assert minimum > 0
    # Remove the path 2--6--12. In a cubic graph an edge-disjoint packing is also
    # vertex-disjoint. Count every unordered packing once by increasing index.
    lost = {2, 6, 12}
    kept = set(range(n)) - lost
    remaining = [uv for uv in pairs if lost.isdisjoint(uv)]
    assert len(remaining) == 29
    degree = Counter(v for uv in remaining for v in uv)
    assert Counter(degree[v] for v in kept) == {2: 5, 3: 16}
    short = [set(c) for c in rings if lost.isdisjoint(c)]
    assert not any(len(c) in (4,8,16) for c in short)
    open_edges = set(remaining)
    trails = [(set(c), edge_set(c)) for c in rings if lost.isdisjoint(c)]
    for p, ep in trails:
        for q, eq in trails:
            if len(p) + len(q) in (8,16) and p.isdisjoint(q):
                open_edges &= ep | eq
    assert not open_edges
    bins = Counter()

    def extend(start, used, lengths):
        if len(used) in (8, 16):
            bins[tuple(sorted(lengths))] += 1
        if len(used) <= 13:
            for i in range(start, len(short)):
                c = short[i]
                if len(used) + len(c) <= 16 and used.isdisjoint(c):
                    extend(i+1, used | c, lengths + [len(c)])

    extend(0, set(), [])
    assert bins == {(3, 5): 5, (3, 13): 36, (3, 3, 10): 18}
    print("order 21, avoiding 2, 6 and 12", sorted(bins.items()), "total", sum(bins.values()))
    print("order 24, 4/8/16-cycle counts", counts[4], counts[8], counts[16])
    print("pairs of total length 16", len(pack), "minimum avoiding any vertex", minimum)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    small_graphs()
    example()
