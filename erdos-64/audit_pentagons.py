"""Audit local paths and possible obstructions for MixedPentagons.md.

Uses only the Python standard library. Run without -O. No graph order cutoff.
"""
from functools import lru_cache
from itertools import combinations, permutations, product, combinations_with_replacement

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# P is a pentagon. T is a theta with branches of lengths 2,3,3.
# X consists of three paths from a centre to the corners of a triangle.
EDGES = {
    "P": [(i, (i+1) % 5) for i in range(5)],
    "T": [(0,2),(2,1),(0,3),(3,4),(4,1),(0,5),(5,6),(6,1)],
    "X": [(0,1),(0,2),(0,3),(1,4),(2,5),(3,6),(4,5),(5,6),(6,4)],
}
COST = {
    "A": (2,5), "B": (3,4), "C": (2,5,6), "U": (3,4,6,7),
    "D": (3,5,6), "E": (4,5,7), "X": (3,4,5,6,7),
}
PORTS = {}
TURN = {}


def local_paths():
    for shape, edges in EDGES.items():
        nbr = {v: set() for edge in edges for v in edge}
        for v,w in edges:
            nbr[v].add(w)
            nbr[w].add(v)
        ports = tuple(sorted(v for v in nbr if len(nbr[v]) == 2))
        PORTS[shape] = ports
        kinds = []
        for v,w in combinations(ports, 2):
            costs = set()

            def walk(path):
                if path[-1] == w:
                    # Internal edges plus one external edge.
                    costs.add(len(path))
                    return
                for z in nbr[path[-1]].difference(path):
                    walk(path + [z])
            walk([v])
            t, = [t for t, values in COST.items() if set(values) == costs]
            TURN[shape,v,w] = TURN[shape,w,v] = t
            kinds.append(t)
        print(shape, "ports", ports, "pair types", "".join(sorted(kinds)))


@lru_cache(None)
def hit_sorted(turns):
    # The set of sums is represented by a bitset.
    mask = 1
    for t in turns:
        old, mask = mask, 0
        for c in COST[t]:
            mask |= old << c
    p = 4
    while p < mask.bit_length():
        if mask & (1 << p):
            return True
        p *= 2
    return False


def hit(turns):
    return hit_sorted("".join(sorted(turns)))


def arithmetic():
    # X contains U. Overapproximate dangerous words by replacing X by U.
    for n in range(2,17):
        bad = []
        for a,b,c in product(range(n),repeat=3):
            u = n-1-a-b-c
            if u < 0 or a > 3*(b+c+u+1) or 4*b > n+2 or a < 2*(b-1):
                continue
            w = "A"*a+"B"*b+"C"*c+"U"*u
            for z in "ABCUDE":
                if not hit(w+z):
                    bad.append(w+"|"+z)
        assert sorted(bad) == {
            2: ["A|E","C|E"], 3: ["AA|A","BU|B"], 4: ["AAA|D"],
            5: ["AAAB|A","AAAU|A"],
        }.get(n, [])
        if bad:
            print("possible exceptions", n, sorted(bad))
    print("All constrained lengths 6 through 16 pass")
    for n in (2,3,4):
        print("unrestricted", n, "misses",
              ["".join(w) for w in combinations_with_replacement(sorted(COST),n)
               if not hit(w)])
    assert hit("AABUA")


def representatives(shape, roles):
    # Exact orbits of ordered tuples of distinct ports under every permutation
    # preserving the cost table. Nothing else is used about a block.
    P = PORTS[shape]
    group = []
    for perm in permutations(P):
        f = dict(zip(P,perm))
        if all(TURN[shape,i,j] == TURN[shape,f[i],f[j]] for i,j in combinations(P,2)):
            group.append(f)
    for r in permutations(P,roles):
        if r == min(tuple(f[i] for i in r) for f in group):
            yield (shape,)+r


def permitted(history, i, t):
    # history[0] may have a preceding entrance outside the window.
    # An unknown earlier turn allows either outcome unless the suffix determines it.
    if t == "B":
        for j in (i-1, i-2):
            if j >= 1 and history[j][3] != "A":
                return False
        if i >= 4 and history[i-3][3] == "B":
            return False
    if t == "A" and i >= 3 and history[i-1][3] == history[i-2][3] == "A":
        if history[i-3][0] == "T" or history[i-3][3] == "A":
            return False
    return True


def test_window(history, end, t, counts):
    # Each record is (shape, incoming port, outgoing port, type).
    # At the first vertex ignore any previously used incoming port.
    shape, incoming = end
    u = len(history)
    exits = [p for p in PORTS[shape] if p != incoming and
             TURN[shape,incoming,p] in t]
    assert len(exits) >= 2
    counts[0] += 1
    choices = []
    for p in exits:
        step = TURN[shape,incoming,p]
        bad = []
        for i,(s,a,b,_) in enumerate(history):
            ordinary = "".join(h[3] for h in history[i+1:])+step
            for q in PORTS[s]:
                if q not in (a,b) and not hit(ordinary+TURN[s,q,b]):
                    bad.append((i,q))
        if not bad:
            return
        choices.append(bad)
    # A simultaneous obstruction has to use distinct ports. Any cycle made
    # by two proposed closing links and the intervening path must miss too.
    for targets in product(*choices):
        if len(set(targets)) < len(targets):
            continue
        counts[1] += 1
        links = [(i,q,p) for p,(i,q) in zip(exits,targets)]
        links.append((u-1,history[-1][2],incoming))  # existing last link
        for (i,p,x),(j,q,y) in combinations(sorted(links),2):
            w = TURN[shape,x,y]
            if i == j:
                w += TURN[history[i][0],p,q]
            else:
                w += TURN[history[i][0],p,history[i][2]]
                w += "".join(v[3] for v in history[i+1:j])
                w += TURN[history[j][0],history[j][1],q]
            if hit(w):
                break
        else:
            raise AssertionError((history,end,t,links))


def windows():
    ends = [r for s in EDGES for r in representatives(s,1)]
    start = [(s,None,p,"?") for s,p in ends]
    inner = [(s,p,q,TURN[s,p,q]) for s in EDGES for s,p,q in representatives(s,2)
             if TURN[s,p,q] in "ABCUX"]
    counts = [0,0]
    for n in range(2,6):
        for v in start:
            for mid in product(inner,repeat=n-2):
                h = (v,)+mid
                if any(not permitted(h,i,h[i][3]) for i in range(1,len(h))):
                    continue
                for end in ends:
                    for t in {"P": ["A","B"], "T": ["CU"], "X": ["X"]}[end[0]]:
                        if permitted(h,len(h),t):
                            test_window(h,end,t,counts)
    print("local histories",counts[0],"simultaneous closures eliminated",counts[1])


if __name__ == "__main__":
    local_paths()
    arithmetic()
    windows()
