# Weighted witnesses from an induced selection budget

Let the points of a generating system be the labels of a
hypergraph, and let its generators be the vertex stars. Each
label has a set of at least two endpoints. Repeated labels at the
same endpoint set are allowed, so unequal tied block sizes count
at their physical sizes. Additional generators may have arbitrary
order and sizes if they are disjoint from the hypergraph labels.

A vertex subset is supported if each selected vertex lies in
some hyperedge wholly contained in the subset. If unsupported
subsets occupy at most one quarter of the Boolean cube, then
**every** hypergraph label is a cardinality-weighted witness,
including in any disjoint exterior product.

## Graphs and local sunflowers

For ordinary graphs, a sufficient condition on (n) vertices is
minimum degree at least (d) where (2^d\ge 2n). A vertex of
degree (d) is selected and isolated in at most (2^{n-d-1})
subsets; summing over vertices bounds the exceptional fraction.
This extends the graph result beyond dense and complete graphs,
but does not cover all graphs.

For hypergraphs, at each center (x) pick incident hyperedges of
the form ({x}\cup P), with their petals (P) pairwise
disjoint. The petals may be different sizes. The number of
subsets containing (x) but no entire chosen incident edge is

    2^(n - 1 - sum_P |P|) × product_P (2^|P| - 1).

The sum of these numbers over centers can be used as the
unsupported-subset bound. For example, if each center has (d)
petals of size (r), the exceptional fraction is at most
((n/2)(1-2^{-r})^d).

## Why a quarter suffices

The members of the generated family are complements of induced
edge sets. Removing unsupported vertices leaves the induced
edges unchanged. Restricting to supported subsets gives exactly
one representative per family member.

Write (M=2^n) and (P) for the number of labels. On the entire
cube any particular label is absent from at most (M/4)
complement sets. Thus the total cardinality of the complements
is at least (3PM/4). For a given label, its weighted score on
each complement of size (s) is (s) minus (2s+1) if the
label is absent. In that case (s\le P-1). So its raw sum is
at least ((P+1)M/4). Dropping each unsupported selection costs
at most (P), giving a strictly positive reserve before any
disjoint exterior product. The ordinary balance also survives
the deletion, which accounts for the exterior sizes.

## Why not simply average over all graph edges?

Even a simple tree can have negative sums of the ordinary and
weighted balances with equal weight on each edge. In the
double star with four leaves attached to each endpoint of the
central edge, the sums are respectively -105 and -241. The
individual leaf-edge witnesses still exist. This is an
obstruction to the uniform aggregate approach, not a
counterexample to the conjecture.

Main Lean declarations:
`cardinalityWeighted_every_log_degree_graph_edge`,
`cardinalityWeighted_every_hypergraph_edge_of_sunflowers`,
and `doubleStar_negative_uniform_weighted_aggregate`.
