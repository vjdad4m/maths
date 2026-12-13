"""An explicit obstruction to simply increasing the endpoint cutoff."""

from collections import Counter


def permitted(m):
    return m >= 3 and (1 << (2*m-1).bit_length()) > 3*m


def example():
    # A decagon with a two-edge path 0--10--3, and four long paths.
    adj = [{(i-1)%10, (i+1)%10} for i in range(10)]
    for a, b, d in ((0,3,2), (1,8,30), (2,5,31), (4,7,254), (6,9,255)):
        arc = [a, *range(len(adj), len(adj)+d-1), b]
        adj.extend(set() for _ in range(d-1))
        for u, v in zip(arc, arc[1:]):
            adj[u].add(v)
            adj[v].add(u)
    return adj


def check():
    adj = example()
    n = len(adj)
    assert n == 577 and len(adj[10]) == 2
    assert Counter(map(len, adj)) == {3: 10, 2: 567}
    assert all(v in adj[u] and u != v for v, row in enumerate(adj) for u in row)
    seen = [False]*n
    cycles = Counter()
    end = Counter()

    def visit(a, b, first, length):
        seen[b] = True
        for c in adj[b]:
            if c == a and length >= 3 and first < b:
                cycles[length] += 1
            if c > a and not seen[c]:
                visit(a, c, c if a == b else first, length+1)
        seen[b] = False

    # Counting each simple cycle once, starting at its minimum label.
    for a in range(n):
        visit(a, a, -1, 1)

    rims = set()
    path = []

    def rooted(b, length):
        if length == n:
            if 10 in adj[b]:
                positions = {x: i for i, x in enumerate(path + [b])}
                rims.add(tuple(sorted(
                    (i, positions[y]) for x, i in positions.items() for y in adj[x]
                    if 1 < positions[y] - i < n-1
                )))
            end[b] += 1
            return
        seen[b] = True
        path.append(b)
        for c in adj[b]:
            if not seen[c]:
                rooted(c, length+1)
        path.pop()
        seen[b] = False

    rooted(10, 1)
    assert cycles[n] and all(permitted(k) for k in cycles)
    assert end and all(len(adj[b]) == 3 for b in end)
    # These are the non-rim edges in the C++ control, after relabelling.
    assert ((1,290), (2,320), (257,321), (258,575), (289,576)) in rims
    assert (sum(cycles.values()), cycles[n], sum(end.values())) == (53, 2, 12)
    assert set(end) == set(range(10))
    print("order 577, attachment 10")
    print("cycles",sum(cycles.values()),"lengths",sorted(cycles))
    print("Hamiltonian cycles",cycles[n],"rooted Hamiltonian paths",sum(end.values()))
    print("rooted path endpoints",sorted(end))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    check()
