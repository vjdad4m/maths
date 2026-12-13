"""Audit chord pairs up to length 170. The proof itself has no cutoff."""
from itertools import combinations

from audit_claw import forbidden


def main():
    permitted_rims = tests = separated = 0
    for n in range(5, 171):
        if forbidden(n):
            continue
        permitted_rims += 1
        p = 1 << (n.bit_length() - 1)
        slack = n - p
        long = set()
        for d in range(2, n//2 + 1):
            if forbidden(d+1) or forbidden(n-d+1):
                continue
            if d <= slack:
                assert d >= 4
                continue
            assert p <= 2*d and 3*(n - 2*d) + 3*slack + 6 < p
            long.add(d)
        # Rotation and reflection put the first chord at (0,d).
        for d in long:
            for a, b in combinations(range(1, n), 2):
                if d in (a, b) or min(b-a, n-b+a) not in long:
                    continue
                tests += 1
                gap = (a + b - d) % n
                s = min(gap, n - gap)
                if s <= slack+1:
                    continue
                assert a < d < b
                x = a + b - d
                assert {x + 2, n - x + 2} == {s + 2, n - s + 2}
                if forbidden(x + 2) or forbidden(n - x + 2):
                    continue
                separated += 1
                assert 3*s > p + 3*slack + 6 and 2*s+2 >= p
    print(f"{permitted_rims} permitted lengths through 170, {tests} balanced pairs "
          f"after fixing the first chord, {separated} admissible separated pairs")


if __name__ == "__main__":
    main()
