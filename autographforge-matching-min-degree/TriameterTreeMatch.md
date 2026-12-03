# An 18-vertex tree refutes the triameter equality row

[AutoGraphForge row 5092](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5092)
predicts that a graph cannot be a tree if its matching number is
three quarters of its triameter minus three halves.

Take a center with seven arms of length two and one arm of length three.
The outer edge on each short arm, together with two disjoint edges on the
path containing the center and the long arm, makes a perfect matching of
size 9. The three ends of the long arm and two short arms realize distances
5, 5 and 4. Every distinct triple has total distance at most twice the sum
of its three heights, hence at most 14. The triameter is therefore 14.

The claimed equality holds: `4 · 9 + 6 = 3 · 14`.
`TriameterTreeMatch.lean` checks the tree, matching and exact triameter
with only the standard kernel axioms. The distance lower bounds use
integer labels that change by at most one across each edge.
