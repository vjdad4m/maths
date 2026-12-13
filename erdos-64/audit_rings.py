"""Audit the bounded local configurations in Rings.md with no graph library."""
from itertools import combinations, product

from audit_claw import forbidden


def chord_pairs(n):
    chords = [(a, b) for a, b in combinations(range(n), 2)
              if 2 <= b-a <= n-2 and not forbidden(1+b-a) and not forbidden(1+n-b+a)]
    for first, second in combinations(chords, 2):
        if len(set(first + second)) != 4:
            continue
        # The four endpoints divide the rim into four arcs. Each
        # alternating pairing of arcs that joins the two chords
        # into a single circuit gives another cycle.
        a, b, c, d = sorted(first + second)
        weights = []
        if (a, b) not in (first, second):
            weights.append(2 + b-a + d-c)
        if (a, d) not in (first, second):
            weights.append(2 + c-b + n-d+a)
        assert any(forbidden(w) for w in weights), (n, first, second, weights)
    turn = {17: 5, 18: 4}.get(n, 1)
    assert (turn, n-turn) not in chords
    return len(chords)


def main():
    lengths = [m for m in range(3, 33) if not forbidden(m)]
    assert lengths == [5, 9, 10, 17, 18, 19, 20, 21]
    print("Individually admissible chords by length", {m: chord_pairs(m) for m in lengths})
    turns = [(a+1, n-2*a) for n in lengths for a in [{17: 5, 18: 4}.get(n, 1)]]
    count = 0
    for n, (s, d) in product(lengths, turns):
        for a in range(1, n//2 + 1):
            values = [x + 1 + y for x, y in product((a, n-a), (s, s+d))]
            assert any(forbidden(w) for w in values)
            count += 1
    print(count, "two-block cases ruled out")
    for m in range(3, 32):
        for (s, d), (t, e) in product(turns, repeat=2):
            vals = (m, m+d, m+e, m+d+e)
            if max(vals) <= 42 and not any(forbidden(w) for w in vals):
                assert m >= 17 and s == t == 2 and (d == 3) != (e == 3)
    print("Ordinary pairs agree with the length restriction.")


if __name__ == "__main__":
    main()
