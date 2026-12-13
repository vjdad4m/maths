#!/usr/bin/env python3
"""Emit a Lean proof for a fixed order of the induced-prefix search.

The generated terms describe suggested splits, exact child states and
six-edge path witnesses. Split.lean verifies each local condition. A
missing admissible child or a bad witness cannot close the root.
"""

import argparse
from itertools import combinations


def old_path(graph, parents, length):
    """Return one simple path joining proposed parents, or None."""
    if len(parents) < 2 or len(graph) < length + 1:
        return None

    def visit(path):
        if len(path) == length + 1:
            return path if path[-1] in parents else None
        for other in sorted(graph[path[-1]].difference(path)):
            found = visit(path + [other])
            if found:
                return found
        return None

    for start in parents:
        found = visit([start])
        if found:
            return found
    return None


def render(items, brackets="[]"):
    return brackets[0] + ",".join(map(str, items)) + brackets[1]


def emit(n):
    print(f"""import Split

namespace Erdos64.Prefix.Split.Order{n}
set_option maxHeartbeats 1500000
private def a0 : State {n} := start 0""")
    last = 0

    def node(expression):
        nonlocal last
        last += 1
        print(f"private def a{last} := {expression}")
        return last

    def prove(graph, retired, index):
        k = len(graph)
        slots = [
            (2 if vertex in (0, retired) else 3) - len(row)
            for vertex, row in enumerate(graph)
        ]
        active = [v for v in range(k) if slots[v]]
        state = f"a{index}"
        header = f"private theorem p{index} : {state}.closed := {state}"
        if not active or sum(slots) > 3 * (n - k) + int(retired is None):
            if not active and retired is not None and k == n:
                raise ValueError(f"surviving graph at order {n}: {graph}")
            print(f"{header}.leaf (by decide +kernel)")
            return

        # Lean checks only that x is active. Pick a vertex with few possible
        # co-parents first, breaking ties by slots then vertex number.
        if n >= 14:
            def score(v):
                count = sum(
                    1 for u in active
                    if v != u and not (graph[u] & graph[v])
                    and not old_path(graph, (v, u), 6)
                )
                return count, slots[v], v

            active = sorted(active, key=score)
        vertex = active[0]
        retirement = "True.intro"
        if retired is None and vertex and slots[vertex] == 1:
            child = node(f"{state}.retire {vertex}")
            prove(graph, vertex, child)
            retirement = f"p{child}"

        children = []
        hints = []
        if k < n:
            for count in range(3):
                for others in combinations(active[1:], count):
                    parents = (vertex,) + others
                    if old_path(graph, parents, 2):
                        continue
                    witness = old_path(graph, parents, 6)
                    if witness:
                        if witness not in hints:
                            hints.append(witness)
                        continue
                    extended = [
                        row | {k} if v in parents else row
                        for v, row in enumerate(graph)
                    ]
                    extended.append(set(parents))
                    child = node(f"{state}.grow {k} {render(parents, '{}')}")
                    prove(extended, retired, child)
                    children.append((parents, child))

        # With no unused label, only retirement can remain.
        label = k if k < n else 0
        proposed = render(render(p) for p, _ in children)
        paths = render(render(p, "⟨⟩") for p in hints)
        obligations = "True.intro"
        for _, child in reversed(children):
            obligations = f"(And.intro p{child} {obligations})"
        print(
            f"{header}.branch {vertex} {label} {render(active)} {proposed} "
            f"{paths} (by decide +kernel) {retirement} {obligations}"
        )

    prove([set()], None, 0)
    print(f"""
theorem refutation : RootRefuted {n} (by decide) := root _ p0
#print axioms refutation
end Erdos64.Prefix.Split.Order{n}""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, choices=(4, 6, 8, 10))
    emit(parser.parse_args().order)
