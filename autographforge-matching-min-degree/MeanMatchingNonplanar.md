# A 14-vertex counterexample to two matching–mean-distance rows

[Normalized rows 5098 and 5099](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5098-L5099)
assert planarity whenever the matching number is at most three halves
the average shortest-path length minus one half. The first row also
asserts connectedness.

Start with K₃,₃ and attach four leaves to each of two vertices on
the same side. The graph is connected, and it retains K₃,₃.
Every edge meets the same three vertices on that side, and the core
has three disjoint edges, so the matching number is exactly 3.
The distance sum over the 91 unordered pairs is 213. Thus the
hypothesis holds: `3 ≤ (3/2)(213/91) − 1/2 = 274/91`.

[MeanMatchingNonplanar.lean](MeanMatchingNonplanar.lean) checks a
finite shortest-distance certificate, the matching number, and the
K₃,₃ parity obstruction to a straight-line drawing without crossings
of independent edges. The obstruction is supplied by the unchanged
`K33SubdivisionParity` module from `autographforge-1122`. The final
Lean theorem uses only the standard kernel axioms.
