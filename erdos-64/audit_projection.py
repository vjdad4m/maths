"""Independent CPU replay of the OpenCL controls. Python 3.10+, no packages."""
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")

HERE = Path(__file__).parent
EMPTY = (1 << 32) - 1


def bits(x):
    while x:
        yield (x & -x).bit_length() - 1
        x &= x - 1


def graph(n, edges):
    nbr = [set() for _ in range(n)]
    for i, j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j and j not in nbr[i]
        nbr[i].add(j)
        nbr[j].add(i)
    assert all(len(row) == 3 for row in nbr)
    return [sum(1 << i for i in row) for row in nbr]


def cycle(N, length):
    # Fix the smallest vertex. Allow chords but no repeated vertices.
    def search(a, path, occupied):
        w = path[-1]
        if len(path) == length:
            return path if N[w] & (1 << a) else None
        for v in bits(N[w] & ~occupied):
            if v > a:
                found = search(a, path + [v], occupied | (1 << v))
                if found:
                    return found
        return None

    for u in range(len(N)):
        found = search(u, [u], 1 << u)
        if found:
            return found
    return None


def systems(N):
    """Solve all A x = 0 or A x = e_i using one elimination over F_2."""
    n = len(N)
    rows = list(N)
    ops = [1 << j for j in range(n)]
    pivots, free = [], []
    for j in range(n):
        k = len(pivots)
        p = next((i for i in range(k, n) if rows[i] >> j & 1), None)
        if p is None:
            free.append(j)
            continue
        pivots.append(j)
        rows[k], rows[p] = rows[p], rows[k]
        ops[k], ops[p] = ops[p], ops[k]
        for i in range(n):
            if i != k and rows[i] >> j & 1:
                rows[i] ^= rows[k]
                ops[i] ^= ops[k]
    for rhs in [0] + [1 << i for i in range(n)]:
        if any(z & rhs for z in ops[len(pivots):]):
            continue
        for mask in range(1 << len(free)):
            x = sum(1 << free[i] for i in bits(mask))
            for j, row, op in zip(pivots, rows, ops):
                bit = ((row & x).bit_count() + (op & rhs).bit_count()) % 2
                x |= bit << j
            assert sum(((r & x).bit_count() % 2) << i for i, r in enumerate(N)) == rhs
            yield x, rhs


def independent(N, s):
    return all(not (N[i] & s) for i in bits(s))


def acceptable(N, s):
    if s.bit_count() < 2 or not independent(N, s):
        return False
    # All odd rows must touch the one branch allowed to lose contacts.
    odd = [r for r in N if (r & s).bit_count() % 2]
    return any(all(r >> d & 1 for r in odd) for d in bits(s))


def counts(N):
    small = {s for s, _ in systems(N) if s and independent(N, s)}
    # A set with two or three odd rows loses its exceptional branch
    # to give a nonempty set with at most one odd row.
    candidates = small | {s | (1 << d) for s in small for d in range(len(N))}
    direct = {s for s in candidates if acceptable(N, s)}
    assert small <= direct
    return (len(N), len(direct), min(direct, default=EMPTY),
            len(small), min(small, default=EMPTY))


def switched():
    """A 54-vertex example with one internal edge on each side."""
    shift = ((0, 0, 0), (0, 1, 3), (0, 3, 2))
    edges = [(0, 13), (27, 41)]
    for i, j, t in product(range(3), range(3), range(9)):
        if (i, j, t) not in ((0, 0, 0), (1, 1, 4)):
            edges.append((9*i+t, 27+9*j+(t+shift[i][j]) % 9))
    return graph(54, edges)


def four_edge_witness(N):
    """Pair the terminals for the 54-vertex control using a spanning tree."""
    S = set(range(18, 27))
    middle = set(range(18))
    terminal = list(range(27, 54))
    owner, ends = {}, {}
    for b in terminal:
        nbr = set(bits(N[b]))
        owner[b], = S & nbr
        ends[b] = sorted(nbr & middle)
        assert 1 <= len(ends[b]) <= 2
    order = [0]
    parent = {}
    for x in order:
        for b in terminal:
            if len(ends[b]) == 2 and x in ends[b]:
                y = sum(ends[b]) - x
                if y not in order:
                    order.append(y)
                    parent[y] = (x, b)
    assert set(order) == middle
    tree = {b for _, b in parent.values()}
    assigned = {x: [] for x in middle}
    for b in terminal:
        if b not in tree:
            assigned[ends[b][0]].append(b)
    for x in reversed(order[1:]):
        y, b = parent[x]
        assigned[x if len(assigned[x]) % 2 else y].append(b)
    assert len(assigned[0]) % 2 == 1
    assigned[0].pop()
    paths = {}
    Q = [0] * 9
    for x, pair in assigned.items():
        if not pair:
            continue
        b, c = pair
        i, j = owner[b], owner[c]
        assert i != j and (i, j) not in paths
        path = [i, b, x, c, j]
        paths[i, j], paths[j, i] = path, path[::-1]
        Q[i-18] |= 1 << (j-18)
        Q[j-18] |= 1 << (i-18)
    assert sorted(z.bit_count() for z in Q) == [2] + [3]*8
    short = cycle(Q, 4) or cycle(Q, 8)
    assert short
    lifted = []
    for x, y in zip(short, short[1:]+short[:1]):
        lifted.extend(paths[18+x, 18+y][:-1])
    assert len(lifted) in (16, 32) and len(lifted) == len(set(lifted))
    assert all(N[a] >> b & 1 for a, b in zip(lifted, lifted[1:]+lifted[:1]))
    print("Two projections, lifted simple cycle", lifted)


def main():
    rows = [tuple(map(int, s.split())) for s in
            (HERE / "projection-cases.txt").read_text().splitlines()]
    assert len(rows) == 24
    failures = [0, 0]
    for k, row in enumerate(rows):
        want, mate = row[:5], row[5:]
        n = len(mate)
        assert all(j != i and mate[j] == i for i, j in enumerate(mate))
        edges = [(i, (i+1) % n) for i in range(n)] + [(i, j) for i, j in enumerate(mate) if i < j]
        N = graph(n, edges)
        assert counts(N) == want
        assert not cycle(N, 4)
        if k < 14:
            assert not cycle(N, 8) and cycle(N, 16)
        else:
            for side in (0, 1):
                assert sum(i % 2 == side == j % 2 for i, j in edges) == 1
        failures[int(k >= 14)] += int(want[1] == 0)
    assert failures == [10, 0]
    print("CPU replay matches 24 GPU controls, candidate masks", sum(1 << w[0] for w in rows))
    print("Without a projection among C4/C8-free controls", failures[0], "of 14")
    N = switched()
    assert not cycle(N, 4) and not cycle(N, 8)
    assert counts(N)[1] == 0
    sols = list(systems(N))
    assert len(sols) == 4 and all(rhs == 0 for _, rhs in sols)
    assert all(not independent(N, s) for s, _ in sols if s)
    witness = cycle(N, 16)
    assert witness
    print("Switched graph, no independent one-defect set, 16-cycle", witness)
    four_edge_witness(N)


if __name__ == "__main__":
    main()
