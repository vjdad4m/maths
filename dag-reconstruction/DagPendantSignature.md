# Reconstruction from a pendant source and a card symmetry

For a loopless digraph, compare the number of vertices of outdegree at
least `k` in the full graph and in a specified deletion card. Its drop
equals one if the deleted vertex itself had outdegree at least `k`,
plus the number of in-neighbors of the deleted vertex whose original
outdegree was exactly `k`. Lean checks this identity at every threshold.

Suppose a loopless digraph on at least five vertices has a source with
just one outgoing arc. Its target has full indegree at least two. The
matched deletion in any deck-equivalent digraph also removes exactly
one arc. The indegree threshold at the original target's degree
distinguishes deleting a source from deleting a sink: removing a
degree-one sink cannot lose a vertex from that threshold. The threshold
also locates the target's indegree class in the card.

If the possible targets form a single automorphism orbit in the card,
every possible reattachment is isomorphic. This is weaker than
requiring the target's card indegree to be unique. For example, take
arcs P→A, R→A, R→B, A→T and B→T. After deleting P, a card symmetry
interchanges A and B. Lean verifies reconstruction even though the
example has neither a separated source nor a separated sink.

The same module separately proves that any loopless digraph with an
isolated vertex is reconstructible on at least three vertices, by
recognizing the card whose arc count is unchanged.
