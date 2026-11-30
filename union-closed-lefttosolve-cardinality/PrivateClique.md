# Private clique forcing at arbitrary rank

Take m ≥ 4 generators, one for each vertex of a complete graph.
Introduce one private coordinate for each edge and one gate for each
vertex. A generator contains its own gate and all private edges
incident to its vertex. Other generators may use the gates freely
but must avoid the private edge coordinates. The resulting family
has a cardinality-weighted witness, with no bound on the number of
vertices or on the ambient family. Each internal generator uses
exactly m coordinates.

The same is true if each coordinate stands for a nonempty tied block
of any size and the blocks are pairwise disjoint. The score still
uses the physical set sizes.

## Why the proof works

Fix an exterior and write S for the selected internal generators.
On the private coordinates, a local trace includes an edge exactly
when S meets it. If at least two vertices lie outside S, the missing
edges recover S. At that rank the ordinary imbalance is

    number of clique edges − 2 × number of edges among unselected vertices.

There may be several gate traces over the same S. Adding another
generator can identify at most two inputs, since it adds only one
gate. Multiplying each layer count by 2 to the power |S| makes its
normalized density monotone. A regular-incidence double count lets
the proof compare these densities between different ranks.

Compare with the reference distribution in which each generator is
selected with probability one third. Before discarding the layers
with at most one unselected vertex, an edge is touched with
probability five ninths. The truncated ordinary moment is still
nonnegative. The weighted moment uses the same imbalance with
the appropriate trace size; a quadratic lower bound proves the
large-m range. The five small values m = 4 through 8 are checked
directly for the arithmetic inequality, not by enumerating families.
Traces with all private edges have nonnegative scores and need
not be counted in this lower bound.

For tied blocks, conditioning on one coordinate's presence preserves
both admissibility of the traces and stability under the internal
moves. Its additional points are therefore paid by the same ordinary
law.

The main declarations are
`cardinalityWeighted_generated_private_clique` and
`cardinalityWeighted_generated_tied_private_clique`. The proof
is divided into the arithmetic, geometry, rank comparison, and
ambient transfer. This is a local sufficient condition, not a claim
that arbitrary high-rank systems contain such a clique.
