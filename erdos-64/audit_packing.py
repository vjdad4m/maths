"""Check the graph side of the dyadic packing argument on every labelled
two-connected block of orders four through six with at most one degree-two
vertex and all other degrees at least three. Uses only the standard library.
"""
from itertools import combinations


def connected(vertices, adj):
    if not vertices:
        return True
    seen = {min(vertices)}
    while True:
        grown = seen.union(*(adj[v] & vertices for v in seen))
        if seen == grown:
            return seen == vertices
        seen = grown


def audit(vertices, edges, adj):
    low = {v for v in vertices if len(adj[v]) == 2}
    s = len(edges) - len(vertices)
    p = 1 << (s.bit_length() - 1)
    cost = {v: len(adj[v]) - 2 for v in vertices}
    assert sum(cost.values()) == 2 * s
    total = 0
    for i in range(len(vertices) + 1):
        for subset in combinations(vertices, i):
            removed = set(subset)
            if not low <= removed or not connected(removed, adj):
                continue
            spent = sum(cost[v] for v in removed)
            if spent > s - p:
                continue
            live = vertices - removed
            boundary = {v for v in live if not removed or adj[v] & removed}
            if any(cost[v] + spent <= s - p for v in boundary):
                continue
            assert sum(len(adj[v] & live) // 2 for v in live) < 3 * p
            # Build the fibres of the mod-two incidence map directly.
            # Keys encode odd-degree vertices, values count edge sets by size.
            table = {0: [1]}
            for u, v in edges:
                if u not in live or v not in live:
                    continue
                toggle = (1 << u) | (1 << v)
                update = {}
                for parity, counts in table.items():
                    for new, shift in [(parity, 0), (parity ^ toggle, 1)]:
                        row = update.setdefault(new, [0] * (len(counts) + 1))
                        for j, count in enumerate(counts):
                            row[j + shift] += count
                table = update
            sizes = table[0]
            assert sum(sizes) >= 2**p
            assert sum(sizes[3*p:]) == 0
            assert sizes[0] == 1 and sum(sizes[p::p]) % 2 == 1
            # Exercise the sharp multiplicity bound with the actual
            # binary dimension, including any extra components.
            dimension = sum(sizes).bit_length() - 1
            assert sum(sizes) == 1 << dimension
            assert 1 + sum(sizes[p::p]) >= 1 << (dimension - p + 1)
            total += 1
    assert total > 0
    return total


def main():
    for n in range(4, 7):
        vertices = set(range(n))
        possible = list(combinations(range(n), 2))
        blocks = sets = 0
        for m in range(3*n // 2, len(possible) + 1):
            for edges in combinations(possible, m):
                adj = [set() for _ in vertices]
                for u, v in edges:
                    adj[u].add(v)
                    adj[v].add(u)
                if min(map(len, adj)) < 2 or sum(len(a) == 2 for a in adj) > 1:
                    continue
                if not all(connected(vertices - {v}, adj) for v in vertices):
                    continue
                sets += audit(vertices, edges, adj)
                blocks += 1
        print(f"order {n}: {blocks} blocks, {sets} maximal deletion sets")


if __name__ == "__main__":
    main()
