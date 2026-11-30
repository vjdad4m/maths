# Cardinality-weighted augmentation methods

A simple sufficient condition for the weighted inequality at a point x
is an injection from sets missing x to sets containing x that strictly
extends every input. Each output then has size at least the original
size plus one, exactly the required amount.

## Anchors and lattices

The map that adds a fixed member B containing x is injective if the
join with B covers every x-avoiding member. Indeed, two inputs with the
same join have a union that still avoids x and is strictly below that
join, so the cover forces the two inputs to be equal. This works for
finite upper semimodular lattices represented by sets with union as
join: choose an atom and a point in its set not in the bottom set.
There is no bound on the sizes of the members.

For a generated family, the same injection also works if every
x-avoiding generator intersecting the anchor has an exterior signal,
a point outside the anchor that no other x-avoiding generator can
supply. The signal recovers that generator after adding the anchor.

## Particular dual graph edges

If every point occurs in exactly two generators, make it an edge
between those generators. Repeated endpoint pairs are allowed and
all edge labels still count separately in the cardinality. Members of
the family are complements of induced edge sets. Each induced edge
set has a unique vertex representative with no isolated vertices.

An edge uv is a weighted witness if it is not the middle edge of
an induced four-vertex path. In a no-isolate representative
containing u and v:

- If it contains an exclusive neighbor a of u, delete v. Common
  neighbors keep u, and exclusive neighbors of v keep their edge
  to a, since otherwise a-u-v-b would be an induced four-vertex path.
- Otherwise, if either endpoint has another selected neighbor,
  delete u. The neighbors of u other than v are also neighbors of v.
- Otherwise delete both endpoints of the isolated edge.

The result has no isolated vertices and adding back {u,v} recovers
the original vertex representative. The corresponding deletion of
edges gives the strict augmentation on the complementary family.
This covers every edge of a P4-free graph and every edge incident to a
simplicial vertex, including a leaf. There is no bound on graph order,
degree, or edge multiplicity.

The hypothesis is also necessary for this fixed-edge monotone
injection: within the four vertices of an induced path, four
no-isolate vertex sets contain the middle edge, and only three
possible smaller no-isolate sets avoid it. This rules out this
injection for that edge, not the weighted conclusion or a different
proof. In particular it is not a result for all graph-generated
families. The ordinary half-frequency result for general dual graphs
is due to [Knill](https://arxiv.org/abs/math/9409215), with an
independent graph proof by [Llano et al.](https://doi.org/10.1002/jgt.20288).

## A separate balance identity

The weighted score at x equals its ordinary balance plus its ordinary
balance within the subfamily containing y, summed over all other
points y. Thus a single x that is nonnegative in all those ordinary
counts would give a weighted witness. This is a reduction of the
weight calculation, not a proof that a common witness exists.

Files: `CardinalityInjectiveAugmentation.lean`,
`CardinalitySemimodularFamilies.lean`,
`CardinalityGraphDerivedFamilies.lean`,
`CardinalityGraphEdgeAugmentation.lean`,
`CardinalityGraphPathObstruction.lean`,
`CardinalityGraphGeneratingTransfer.lean`, and
`CardinalityConditionedBalances.lean`.
