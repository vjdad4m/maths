"""Finite local tests for Singleton.md and ExceptionalEdge.md. Run from erdos-64 with Python 3."""
from collections import Counter
from itertools import combinations, permutations, product

from audit_pentagons import COST, EDGES, PORTS, TURN, hit, local_paths, representatives

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def lengths(turns):
    values = {0}
    for t in turns:
        values = {v+c for v in values for c in COST[t]}
    return values


def control():
    # Include the internal edges, so the test also sees cycles not prescribed
    # by the turn lists. This partial graph is not cubic at unused ports.
    adj = {}

    def edge(a, b):
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)

    root = (0, 0)
    prev = root
    for i, shape in enumerate("PPTPPP", 1):
        for a, b in EDGES[shape]:
            edge((i, a), (i, b))
        entry, exit_ = (3, 4) if shape == "T" else (0, 1)
        edge(prev, (i, entry))
        prev = (i, exit_)
    for p in (2, 3):
        edge((6, p), root)

    def cycles():
        sizes = set()
        def visit(start, last, used):
            for y in adj[last]:
                if y == start and len(used) >= 3:
                    sizes.add(len(used))
                elif y > start and y not in used:
                    visit(start, y, used | {y})
        for x in adj:
            visit(x, x, {x})
        return sizes

    long = {14, 15, *range(17, 32)}
    assert lengths("SAACAAB") == long
    assert lengths("SA") == {3, 6}
    assert cycles() == long | {3, 5, 6}
    print("Forced B control, all simple cycle lengths", sorted(cycles()))
    # The U exit at the earlier T cannot return in this configuration.
    assert hit("SU") and hit("SAAU")
    for t in "AB":
        assert hit(t+"U") and hit(t+"AU")


def short():
    misses = {}
    for n in range(2, 17):
        for a, b, c in product(range(n), repeat=3):
            u = n-1-a-b-c
            if u < 0 or a > 3*(b+c+u+1) or 4*b > n or a < 2*b:
                continue
            w = "A"*a+"B"*b+"C"*c+"U"*u
            if not hit(w+"S"):
                misses.setdefault(n, set()).add(w)
    assert misses == {2: {"A", "C"}, 3: {"CU", "AU"},
                      6: {"A"*a+"C"*(5-a) for a in range(5)},
                      7: {"AAAABC", "AAAAAB"}, 8: {"AAAAAAC"}}
    print("Possible returns to S before checking order",
          [(n, sorted(ws)) for n, ws in misses.items()])


def offer(h):
    special = (len(h) >= 3 and h[-1][3] == h[-2][3] == "A" and
               (h[-3][0] == "T" or h[-3][3] == "A"))
    return "B" if special else "A"


def blockages(history, end, offers, forbidden=hit, reserved=()):
    # Records are (shape, incoming, outgoing, type), starting at index 0.
    shape, incoming = end
    u = len(history)
    exits = [p for p in PORTS[shape] if p != incoming and
             TURN[shape, incoming, p] in offers]
    choices = []
    for p in exits:
        step = TURN[shape, incoming, p]
        bad = []
        for i, (s, a, b, _) in enumerate(history):
            ordinary = "".join(h[3] for h in history[i+1:])+step
            for q in PORTS[s]:
                if (q not in (a, b) and (i, q) not in reserved and
                        not forbidden(ordinary+TURN[s, q, b])):
                    bad.append((i, q))
        if not bad:
            return
        choices.append(bad)
    for targets in product(*choices):
        if len(set(targets)) < len(targets):
            continue
        links = [(i, q, p) for p, (i, q) in zip(exits, targets)]
        links.append((u-1, history[-1][2], incoming))
        for (i, p, x), (j, q, y) in combinations(sorted(links), 2):
            w = TURN[shape, x, y]
            if i == j:
                w += TURN[history[i][0], p, q]
            else:
                w += TURN[history[i][0], p, history[i][2]]
                w += "".join(v[3] for v in history[i+1:j])
                w += TURN[history[j][0], history[j][1], q]
            if forbidden(w):
                break
        else:
            yield (u+1, "".join(v[3] for v in history[1:]), shape, offers,
                   tuple(sorted(i for i, q in targets)),
                   tuple(sorted(q for i, q in targets if i == 0)))


def windows():
    inner = [(s, p, q, TURN[s, p, q]) for s in EDGES for _, p, q in representatives(s, 2)
             if TURN[s, p, q] in "ABCUX"]
    ends = [r for s in EDGES for r in representatives(s, 1)]
    bad = Counter()
    def visit(h):
        for end in ends:
            typ = {"P": offer(h), "T": "CU", "X": "X"}[end[0]]
            bad.update(row[:-1] for row in blockages(h, end, typ))
        if len(h) == 7:
            return
        for v in inner:
            if v[0] != "P" or v[3] == offer(h):
                visit(h+(v,))
    visit((("S", None, 0, "?"),))
    assert set(bad) == {(7, "AAABA", "P", "A", (0, 2)),
                        (7, "AACAA", "P", "B", (0, 0)),
                        (7, "CAABA", "P", "A", (0, 2))}
    print("Dead ends before changing an earlier turn", sorted(bad.items()))
    # At component 5 after AAAB the alternate A cannot return to S.
    assert hit("SAAABA")
    # Parallel pentagon links, three turns including A and B, and every
    # four-pentagon cycle lift. The two distinct fresh exits close SABA.
    assert all(hit("".join(w)) for n in (2, 4) for w in product("AB", repeat=n))
    assert all(hit("AB"+t) for t in "AB")
    assert 8 in lengths("SABA")
    print("Earlier U and alternate A continuation checks passed")



def through_edge(turns):
    return hit(turns) or (("Q" in turns or "S" in turns) and 5 in lengths(turns))


def edge_short():
    for z in "SQ":
        misses = {}
        for n in range(2, 17):
            for a, b, c in product(range(n), repeat=3):
                u = n-1-a-b-c
                if u < 0 or a > 3*(b+c+u+1)+1 or 4*b > n or a < 2*b:
                    continue
                w = "A"*a+"B"*b+"C"*c+"U"*u
                if not through_edge(w+z):
                    misses.setdefault(n, set()).add(w)
        expected = {
            "S": {2: {"A", "C"}, 3: {"AU", "CU"}, 5: {"AAAA"},
                  6: {"A"*a+"C"*(5-a) for a in range(5)},
                  7: {"AAAAAB", "AAAABC"}, 8: {"AAAAAAC"},
                  9: {"AAAAAAAB", "AAAAAAAU"}},
            "Q": {3: {"AA", "AC", "CC"}, 5: {"AAAB", "AAAU"}, 9: {"AAAAAAAC"}},
        }
        assert misses == expected[z]
        print("Possible returns to", z, "before checking order",
              [(n, sorted(ws)) for n, ws in misses.items()])


def edge_windows(repair):
    inner = [(s, p, q, TURN[s, p, q]) for s in EDGES for _, p, q in representatives(s, 2)
             if TURN[s, p, q] in "ABCUX"]
    ends = [r for s in EDGES for r in representatives(s, 1)]
    bad = Counter()
    reserved = {(0, 2), (0, 3), (4, 2), (4, 3)} if repair else set()
    def visit(h):
        early = len(h) == 1 or (len(h) == 3 and h[1][3]+h[2][3] == "AA")
        for end in ends:
            typ = {"P": offer(h), "T": "U" if early else "CU", "X": "X"}[end[0]]
            bad.update(blockages(h, end, typ, through_edge, reserved))
        if len(h) == (8 if repair else 7):
            return
        for v in inner:
            if v[0] == "P" and v[3] != offer(h):
                continue
            if v[0] == "T" and early and v[3] != "U":
                continue
            visit(h+(v,))
    start = (("R", None, 0, "?"),)
    if repair:
        start += (("P", 0, 1, "A"),)*4
    visit(start)
    if repair:
        assert set(bad) == {(7, "AAAAB", "P", "A", (0, 2), (1,))}
    else:
        assert set(bad) == {(5, "AAA", "P", "B", (0, 0), (2, 3)),
                            (7, "AAABA", "P", "A", (0, 2), (1,))}
    print("Root edge obstructions, repair", repair, sorted(bad.items()))


def edge_checks():
    PORTS["R"] = tuple(range(4))
    COST["Q"] = (2,)
    for i, j in permutations(range(4), 2):
        TURN["R", i, j] = "S" if i//2 == j//2 else "Q"
    edge_short()
    edge_windows(False)
    edge_windows(True)
    edge_repairs()

def direct_cycles(links):
    # A port of R is one of four edge slots on just two vertices.
    # Build the graph before contraction and search simple cycles directly.
    adj = {}
    def vertex(slot):
        i, p = slot
        return (i, p//2 if i == 0 else p)
    def edge(a, b):
        assert a != b and b not in adj.get(a, ())
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)

    used = set()
    indices = set()
    for a, b in links:
        assert a not in used and b not in used and a[0] != b[0]
        used.update((a, b))
        indices.update((a[0], b[0]))
        edge(vertex(a), vertex(b))
    for i in indices:
        if i == 0:
            edge((0, 0), (0, 1))
        else:
            for x, y in EDGES["P"]:
                edge((i, x), (i, y))
    assert max(map(len, adj.values())) <= 3
    found = set()
    def visit(first, last, path):
        for w in adj[last]:
            if w == first and (len(path) in (4, 8, 16) or (len(path) == 5 and first[0] == 0)):
                found.add(len(path))
            elif first < w and w not in path and len(path) < 16:
                visit(first, w, path | {w})
    for x in adj:
        visit(x, x, {x})
    return found


def edge_repairs():
    # Rotations/reflections fix each entry at 0 and A/B exits at 1/2.
    # At the last P we can fix the offered A toward R at 1.
    def path(w):
        return [((0, 0), (1, 0))] + [
            ((i, 1 if t == "A" else 2), (i+1, 0)) for i, t in enumerate(w, 1)]
    early = {"SU": 4, "QU": 8, "SAAU": 8, "QAAU": 16}
    assert all(n in lengths(w) for w, n in early.items())
    assert all(hit(t+"U") and hit(t+"AU") for t in "AB")
    assert all(any(TURN["T", i, j] == "U" for j in PORTS["T"] if i != j)
               for i in PORTS["T"])
    tests = 0
    for q in (2, 3, 4):
        # AAABA. Try every old free port for the other A at P5.
        links = path("AAABA") + [((6, 1), (0, 1)), ((6, 4), (2, q))]
        used = {p for link in links for p in link}
        for i in range(7):
            if i == 5:
                continue
            for j in PORTS["R" if i == 0 else "P"]:
                if (i, j) not in used:
                    assert direct_cycles(links + [((5, 4), (i, j))])
                    tests += 1
    # AAA. Both B slots of P4 attach to the far side.
    links = path("AAA") + [((4, 2), (0, 2)), ((4, 3), (0, 3))]
    for p in (1, 4):
        assert direct_cycles(links + [((4, p), (0, 1))]) & {4, 5}
        tests += 1
        for i, j in [(1, 2), (1, 3), (1, 4), (3, 2), (3, 3), (3, 4)]:
            assert direct_cycles(links + [((4, p), (i, j))])
            tests += 1
    for x, y in permutations((2, 3, 4), 2):
        assert direct_cycles(links + [((4, 1), (2, x)), ((4, 4), (2, y))])
        tests += 1
    # AAAAB after the repair. Only the four blocks on the closing cycle.
    cycle = [((0, 2), (4, 2)), ((4, 1), (5, 0)), ((5, 2), (6, 0)), ((6, 1), (0, 1))]
    assert 16 in direct_cycles(cycle)
    print("Direct checks of earlier exits", tests, "final cycle length 16")


if __name__ == "__main__":
    local_paths()
    # The first link and up to four offered returns to S. All choices
    # there are equivalent, even if its actual degree is larger.
    PORTS["S"] = tuple(range(5))
    COST["S"] = (1,)
    for i, j in permutations(range(5), 2):
        TURN["S", i, j] = "S"
    control()
    short()
    windows()
    edge_checks()
