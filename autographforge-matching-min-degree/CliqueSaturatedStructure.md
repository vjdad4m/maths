# A clique that saturates the matching bound forces a cograph

[Normalized rows 5101 and 5102](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5101-L5102)
hold for all finite simple graphs: if twice the matching number is
at most the clique number, the graph is chordal and has no induced
four-vertex path.

Choose a maximum clique C and let the matching number be m. The
clique has size 2m or 2m+1, since a larger clique alone would match
m+1 edges. An edge entirely off C could be added to m disjoint
edges in C. If C has size 2m+1, matching the clique after removing
one vertex also rules out all edges from that vertex to the outside.
If C has size 2m, two disjoint edges from C to the outside would
leave a clique of size 2m−2, against maximal matching size m.
Thus the vertices off C form an independent set, and no two
crossing edges are disjoint.

Eliminating outside vertices before C proves chordality. An induced
four-vertex path in this split partition must place its two inner
vertices in C, so its two end edges would give the forbidden disjoint
crossing edges. The Lean proof uses only the standard kernel axioms.

To replay the cross-directory imports, use the `ChordalBasis` module
from `autographforge-book-forts`, which provides the elimination-order
lemma.

## Exact characterization

[CliqueSaturatedConverse.lean](CliqueSaturatedConverse.lean) proves the
converse. The matching condition holds
exactly when there is a maximum clique C whose outside is independent,
no two crossing edges are
disjoint, and either C has even size or C has no crossing edges.

Indeed, those restrictions mean a matching uses at most one outside
vertex, and none when the clique has odd size. Counting endpoints and
using parity gives the bound. The same file shows that the crossing
edges, when present, all have one common endpoint: either a vertex of
C or a vertex outside C.
