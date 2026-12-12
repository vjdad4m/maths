"""Direct, symmetry-free SAT control on the small orders.

Generate the input here, ask CaDiCaL for an ASCII LRAT refutation, and
replay every addition by reverse unit propagation in this process.
No proof hint or clause from the solver is accepted without checking.
"""
import argparse
from itertools import combinations, permutations
from math import comb, perm
from pathlib import Path
import subprocess
import tempfile


def clauses(n):
    edges = dict(zip(combinations(range(n), 2), range(1, comb(n, 2) + 1)))

    def edge(i, j):
        return edges[min(i, j), max(i, j)]

    for v in range(n):
        d = 2 if v < 2 else 3
        row = [edge(v, w) for w in range(n) if v != w]
        # At most d, then at least d.
        yield from combinations([-x for x in row], d + 1)
        yield from combinations(row, n - d)
    for k in (4, 8):
        for vertices in combinations(range(n), k):
            for tail in permutations(vertices[1:]):
                if tail[0] < tail[-1]:
                    cycle = (vertices[0],) + tail
                    yield tuple(-edge(cycle[i-1], cycle[i]) for i in range(k))


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def replay(db, path):
    # Ignore deletions. Retaining all proved clauses is sound for RUP.
    checked = 0
    empty = False
    for line in path.read_text().splitlines():
        fields = line.split()
        if fields[1] == "d":
            continue
        k, *rest = map(int, fields)
        require(0 < k and k not in db and rest[-1] == 0, "bad addition")
        cut = rest.index(0)
        clause, hints = tuple(rest[:cut]), rest[cut + 1:-1]
        require(hints and all(h > 0 for h in hints), "missing or non-RUP hints")
        # Initially force every literal of the proposed clause to false.
        false = set(clause)
        require(not any(-t in false for t in false), "tautological input")
        for h in hints:
            premise = db[h]
            require(not any(-t in false for t in premise), "satisfied premise")
            remaining = set(premise) - false
            if not remaining:
                break
            require(len(remaining) == 1, "non-unit premise")
            false.add(-remaining.pop())
        else:
            raise ValueError("no conflict")
        db[k] = clause
        checked += 1
        empty |= not clause
    require(empty, "no empty clause")
    return checked


def check(n, solver, work, verify_only):
    db = dict(enumerate(clauses(n), 1))
    count = len(db)
    expected = sum(comb(n - 1, d + 1) + comb(n - 1, n - d)
                   for d in [2, 2] + [3] * (n - 2))
    expected += sum(perm(n, k) // (2*k) for k in (4, 8))
    require(count == expected, "unexpected CNF length")
    inp, out = work / f"{n}.cnf", work / f"{n}.lrat"
    if not verify_only:
        with inp.open("w") as f:
            print("p cnf", comb(n, 2), count, file=f)
            for clause in db.values():
                print(*clause, 0, file=f)
        result = subprocess.run([solver, "-q", "--plain", "--lrat", "--no-binary",
                                 str(inp), str(out)], stdout=subprocess.PIPE)
        require(result.returncode == 20, f"expected UNSAT at {n}")
    steps = replay(db, out)
    print(f"n={n} clauses={count} checked_additions={steps} verified=UNSAT", flush=True)


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("--solver", default="cadical")
    files = args.add_mutually_exclusive_group()
    files.add_argument("--save", type=Path, help="fresh directory for CNF and LRAT files")
    files.add_argument("--verify", type=Path,
                       help="check existing LRAT files against freshly generated clauses")
    options = args.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        dest = options.verify or options.save or Path(tmp)
        if options.save:
            dest.mkdir()
        for order in (4, 6, 8, 10):
            check(order, options.solver, dest, options.verify is not None)
