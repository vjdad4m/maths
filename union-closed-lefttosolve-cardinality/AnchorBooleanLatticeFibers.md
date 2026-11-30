# Boolean and lattice trace fibers

Choose an anchor member \(T\) and group the family by the exterior
\(A\setminus T\). Within each group, retain the traces \(A\cap T\).
Union closure gives union closure of each trace family and puts
the full trace \(T\) in every occupied group.

**Boolean fibers.** If each trace family is also closed under relative
complement in \(T\), every point of \(T\) is a weighted witness.
The Boolean atoms do not have to agree across fibers. To see this,
fix \(x\in T\) and intersect all traces containing \(x\) to get its
minimal block \(D_x\). Complement closure implies that a trace missing
\(x\) is disjoint from \(D_x\). Adding \(D_x\) is therefore an
injective, size-increasing pairing from traces missing \(x\) to traces
containing it. That pays both the local weighted score and the
ordinary balance, so arbitrary exterior sizes do not affect the sign.
See `CardinalityBooleanTraceFibers.lean`.

**Lattice fibers.** Intersection closure suffices at a given point
\(x\) under a weaker directional condition. Among points \(y\) implied
by \(x\) (every trace containing \(x\) contains \(y\)), every such
\(y\) must either be in every trace or occur no more often than \(x\).
In the latter case \(x\) and \(y\) occur in exactly the same traces.
Consequently all traces missing \(x\) have the same intersection
with \(D_x\): just the mandatory points in that block. The same
injection works. If one point satisfies this condition in every
occupied fiber, it is a global witness. See
`CardinalityLatticeTraceFibers.lean`.

These are arbitrary-order results. They do not require the full family
to be a lattice, nor a Cartesian product between the anchor and its
exterior.
