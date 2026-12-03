# Reconstruction from a universal emitter

Let a loopless height-one digraph have at least five vertices. An
emitter is a vertex of positive outdegree; a receiver has outdegree
zero. Suppose an emitter points to every receiver. Then the full
deletion deck reconstructs the digraph if at least one positive
integer up to that emitter's outdegree is absent from the outdegree
profile. In particular this holds if no vertex has outdegree one,
or if there are more receivers than emitters. Repeated degrees may
have arbitrary multiplicities.

Deleting this emitter has a threshold signature with a unit in every
position up to its outdegree. Deleting a receiver has a signature
counting predecessors of each outdegree. The missing degree makes
the two signatures different, so a matching card in a comparison
digraph must delete an emitter of the same outdegree. The deck also
recovers the number of receivers. In both graphs the deleted emitter
therefore points to every receiver; the card isomorphism recovers the
remaining arcs and extends over the deleted vertex.

The theorem against arbitrary comparison digraphs is checked in
`DagUniversalEmitter.lean`. An explicit example has consecutive
emitter degrees 2, 3, 4, 5, repetitions at both 2 and 3, and no
separating sink in the displayed orientation. The proof uses only
`propext`, `Classical.choice`, and `Quot.sound`.

Two universal emitters also suffice without any missing degree: each
receiver has at least two predecessors in their common outdegree class,
whereas deleting an emitter has signature one in that position. The
same reconstruction proof therefore applies.
