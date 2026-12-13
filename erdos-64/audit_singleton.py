"""Finite local tests for Singleton.md. Run from erdos-64 with Python 3."""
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


def blockages(history, end, offers):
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
                if q not in (a, b) and not hit(ordinary+TURN[s, q, b]):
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
            if hit(w):
                break
        else:
            yield (u+1, "".join(v[3] for v in history[1:]), shape, offers,
                   tuple(sorted(i for i, q in targets)))


def windows():
    inner = [(s, p, q, TURN[s, p, q]) for s in EDGES for _, p, q in representatives(s, 2)
             if TURN[s, p, q] in "ABCUX"]
    ends = [r for s in EDGES for r in representatives(s, 1)]
    bad = Counter()
    def visit(h):
        for end in ends:
            typ = {"P": offer(h), "T": "CU", "X": "X"}[end[0]]
            bad.update(blockages(h, end, typ))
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
