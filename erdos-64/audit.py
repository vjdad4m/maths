"""Cross-check whole labelled graph sets. Uses only the Python standard library."""
from itertools import combinations, permutations
from pathlib import Path
import subprocess
import sys


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def connected(n, edges):
    reached = {0}
    for _ in range(n):
        for i, j in edges:
            if i in reached or j in reached:
                reached.update([i, j])
    return len(reached) == n


def graph_code(edges):
    return sum(1 << (8 * min(i, j) + max(i, j)) for i, j in edges)


def labelled(n, cap):
    """Directly choose the final edge set with defects labelled 0, 1."""
    goal = [2, 2] + [3] * (n - 2)
    rows = [set() for _ in goal]

    def path(start, here, used, length):
        if len(used) == length:
            return start in rows[here]
        return any(path(start, w, used | {w}, length)
                   for w in rows[here] - used if w > start)

    def fill(v):
        if v == n:
            edges = [(i, j) for i in range(n) for j in rows[i] if i < j]
            if not connected(n, edges):
                return
            if any(path(i, i, {i}, k) for k in (4, 8) if k <= min(n, cap)
                   for i in range(n)):
                return
            yield graph_code(edges)
            return
        available = [j for j in range(v + 1, n) if len(rows[j]) < goal[j]]
        for later in combinations(available, goal[v] - len(rows[v])):
            for j in later:
                rows[v].add(j)
                rows[j].add(v)
            yield from fill(v + 1)
            for j in later:
                rows[v].remove(j)
                rows[j].remove(v)
    return set(fill(0))


def relabel(adj):
    """Recover every labelling of a generated completion with defects at 0, 1."""
    n = len(adj)
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if adj[i] >> j & 1]
    require(connected(n, edges), "disconnected output")
    require(all(a < (1 << n) and not (a >> i & 1) for i, a in enumerate(adj)),
            "invalid mask or loop")
    require(all((a >> j & 1) == (b >> i & 1) for i, a in enumerate(adj)
                for j, b in enumerate(adj)), "asymmetric output")
    defects = [i for i, a in enumerate(adj) if a.bit_count() == 2]
    others = [i for i, a in enumerate(adj) if a.bit_count() == 3]
    require(len(defects) == 2 and len(others) == n - 2, "bad degrees")
    for d in permutations(defects):
        for p in permutations(others):
            labels = dict(zip(d + p, range(n)))
            yield graph_code((labels[i], labels[j]) for i, j in edges)


def audit(exe):
    for cap in (0, 4, 8, 16):
        expected = {n: labelled(n, cap) for n in (4, 6, 8)}
        for flags in ([], ["--plain"]):
            lines = subprocess.check_output(
                [exe, "8", str(cap), "--emit", *flags], text=True).splitlines()
            actual = {n: set() for n in expected}
            for line in lines:
                if line.startswith("graph "):
                    _, n, *adj = line.split()
                    require(int(n) == len(adj), "wrong number of masks")
                    actual[int(n)].update(relabel(list(map(int, adj))))
            require(actual == expected, f"labelled sets differ at {cap} {flags}")
        print(f"cap={cap} labelled sets match in both modes",
              *(f"n={n} count={len(xs)}" for n, xs in expected.items()))
    small = subprocess.check_output([exe, "24", "8"], text=True).splitlines()
    require("n=24 hits=16177" in small, "relaxed 24-vertex control failed")
    print("cap=8 n=24 completed branches=16177")


if __name__ == "__main__":
    audit(str(Path(sys.argv[1]).resolve()))
