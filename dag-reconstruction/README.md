# Directed graph reconstruction in Lean

## Reconstruction of DAGs with locally bridged spanning paths

### The theorem

Let G be a finite directed acyclic graph on N ≥ 5 vertices with a directed spanning
path v₀ → … → vₙ₋₁. For each missing two-step shortcut vᵢ → vᵢ₊₂, require
the three-step arcs vᵢ₋₁ → vᵢ₊₂ and vᵢ → vᵢ₊₃ when those vertices are
in range. All other arcs may be chosen arbitrarily subject to acyclicity.
Then G is determined up to isomorphism by the multiset of its unlabeled
single-vertex deletions, even when the comparison is an arbitrary digraph.

Equivalently, for a DAG with a directed spanning path, the local condition
says that the reachability order of every card has at most one incomparable
pair. The forward implication follows by crossing the unique possible gap
with the two bridging arcs. For the converse, a deletion inside a missing
two-step shortcut disconnects one adjacent pair in its inherited order. If
the respective three-step bridge is missing, a distance-two pair in that
card is also incomparable: it lacks the direct arc and the two-step route
uses the missing adjacent arc.

There is no restriction on the count or placement of missing two-step
shortcuts. In particular, they may all be absent. The bound is sharp:
the four-vertex chain with an extra first-to-last arc and the directed
diamond have the same deck, but only the chain has a directed path through
all four vertices.

This is a complete infinite family for the question posed in
[MathOverflow 105613](https://mathoverflow.net/questions/105613).
It does not settle the unrestricted conjecture.

## Proof outline

1. **Recognize acyclicity.** All cards are DAGs. If a reconstruction H had
   no source, then deleting p would reveal a source whose only predecessor
   in H was p. These sources must be distinct as p varies, forcing every
   vertex to have indegree one. A two-arc incoming fork in the deck rules
   that out. All proper subsets already have a source because they occur
   in DAG cards. Thus H has a topological numbering.

2. **Identify each card.** Deleting an endpoint or a vertex whose two-step
   shortcut exists leaves a directed spanning path, and the card's
   topological order is unique. Other cards have exactly two possible
   topological orders, differing by a swap of the two adjacent incomparable
   vertices. Their rank is intrinsic.

3. **Recognize the spanning path of H.** If three cards have spanning paths
   then H cannot be missing an adjacent arc: that missing arc would survive
   all deletions except the two endpoints. If all two-step shortcuts are
   absent, only the two endpoint cards are good. A missing adjacent arc in H
   would survive all other deletions and could appear at only two successive
   ranks. But the exceptional cards of G have gap ranks 0 and 2 among
   their gaps, impossible for N ≥ 5.

4. **Match the exceptional deletion indices.** Now the location of a card's
   adjacent gap determines which vertex of H was deleted. The order is
   fixed outside the single adjacent swap.

5. **Recover every arc by increasing distance in the spanning path.** For
   a pair (i,j), compare the counts at coordinates (i,j−1) in the good
   ordered cards. Deleting a vertex strictly between i and j reads the
   target long arc. Deleting outside reads a shorter arc already known.
   If some good deletion is internal, the target entries agree. If all
   internal deletions are exceptional, use one such card: for distance two
   the arc is the known missing shortcut, for distance three the required
   bridge and its neighboring spine edge are both present, and for greater
   distances one can delete at least two places from both endpoints. The
   possible swap then does not affect either endpoint.

## Checked Lean statements

- DagPathSquare.reconstruct_from_pathSquare: positive at N ≥ 4 when all
  two-step shortcuts are present.
- DagPathDense.reconstruct_unlabeled_bridge: bridged-spine theorem,
  fully relabeling-invariant at N ≥ 5.
- DagPathDense.reconstruct_near_total_cards: equivalent hypothesis on
  the incomparability of deletion cards, in a fixed forward numbering.
- DagPathDense.bridge_sharp_at_four: exact same-deck, nonisomorphic
  counterexample at four vertices.
- DagPairSmall.reconstruct_matrix: an independent formalization of the
  [Manvel–Stockmeyer ordered matrix reconstruction theorem](https://doi.org/10.1080/0025570X.1971.11976153)
  for entries in any type, including the sharp order-five threshold.

The kernel audits of these statements report only propext, Classical.choice,
and Quot.sound. No placeholders, assumed lemmas, or native evaluation.

Compilation order: DagPathSquare, DagOrderedDeck, DagPairSmall; then
DagPathExtra, DagPathMany, DagPathDense. The only cross-dependency between
the two chains is DagPathSquare. Use Lean 4.33.1 and the pinned Mathlib
checkout used for the prior morning results.

For a separate machine, use Mathlib v4.33.1
(commit `0df444a360eaa60ab8c11dca51a86af692955474`, as pinned by
Formal Conjectures). After setting up that release and downloading its
build cache, run `verify.sh /path/to/mathlib4` from the unpacked bundle
with Lean 4.33.1 on PATH. The script performs a strict proof replay.

## Dominating sources and sinks: a second, independent infinite class

`DagUniversal.lean` works without a spanning path or density hypotheses. Call a
vertex a universal source if it has an arc to each other vertex, no arcs
entering it, and no loop. A universal sink reverses those conditions.

- `DagUniversal.reconstruct_universal_source` and
  `DagUniversal.reconstruct_universal_sink`: graphs on at least five vertices
  with such a vertex are reconstructible among all digraphs. This even allows
  loops at vertices other than the source or sink.
- `DagUniversal.reconstruct_universal_source_wf` and
  `DagUniversal.reconstruct_universal_sink_wf`: for DAGs, four vertices suffice,
  still with no acyclicity assumption on the comparison graph.
- `DagUniversal.general_sharp_at_four`: a directed triangle with an added
  source has the same deck as a directed triangle with an added sink; the
  graphs are not isomorphic.
- `DagUniversal.dag_sharp_at_three`: the out-fork and the in-fork have
  the same deck and are not isomorphic.

The proof has two parts. If two different deletion cards show the same
universal source, it is universal in the whole graph. If their sources are
different, at least one deletion hides the other card's source. Four cards
cannot all have different sources. Three can, but then the three sources form
a directed triangle. That triangle would survive in some deletion card of a
graph on at least four vertices, which is impossible if the deck came from
a DAG.

Once each graph has a universal source, peel off universal sources until none
remains. Any induced subgraph without a universal source avoids every peeled
vertex. The entire unpeeled core appears inside the card obtained by deleting
the first source. It therefore embeds in the other graph's core, and vice
versa. The cores have the same size and are isomorphic. Reattach the same
number of sources to recover the full isomorphism. This also gives a decoder:
peel each card, take a largest remaining core, and add back sources up to
the original order.

## Independent source or sink layers

`DagDegreeDeck.lean` verifies that the full indegree distribution of any
digraph at order at least five is deck-reconstructible, counting only
off-diagonal edges. If there are (n+1) vertices and (x_k) of indegree (k),
the sum of the per-card counts at (k) equals
((n-k)x_k + (k+1)x_{k+1}). Any nonzero difference at (x_n) between
solutions of this recurrence forces a difference of magnitude
at least (n(n-1)/2 > n+1) at (x_{n-2}). If the top entry agrees,
the recurrence forces agreement all the way down. The outdegree result
follows by reversing arcs. Degree-pair reconstructibility for loopless
digraphs from order five is already in the literature, e.g.
[Ramachandran](https://www.tandfonline.com/doi/abs/10.1080/09728600.2022.2057259).
The formalization here isolates the marginal with an elementary proof.

`DagSourceLayer.lean` verifies reconstructibility from order four if
a loopless digraph has at least two sources and every source points to every
non-source. The comparable graph need not be acyclic. For acyclic originals,
the same result allows a single source. Reverse arcs for sinks. The in-fork
and out-fork show the bound is sharp. With multiple sources, a non-source
has indegree at least two, so no deletion creates a new source. The cards
with one fewer source identify the deleted source; an isomorphism of such
cards extends by restoring exactly its required arcs. At order four the
general degree argument is insufficient; the original's two or more
sources and absence of indegree one rule out the ambiguity.

`DagSourceTwins.lean` and `DagSourceTwinsTwo.lean` prove a broader, sharp
theorem: a loopless digraph on at least four vertices is reconstructible
among all digraphs if it has at least two sources and all sources have the
same outgoing neighborhood. That neighborhood can omit some or all non-sources,
and the residual graph need not be acyclic. The in-fork and out-fork make the
order-four lower bound sharp. Reversing all arcs gives the sink theorem.

Deleting an original source creates no new source when the original sources
are twins. The cards with one fewer source therefore identify the deleted
source in both graphs. To establish that the comparison graph's own sources
are twins, split into two cases:

- With at least three sources, delete a third one to compare the outgoing arcs
  of the other two to any given non-source.
- With exactly two, any vertex receiving an arc from a source must have at
  least two predecessors; otherwise deleting that source would create a new
  source. If there are at least two eligible targets, at least two non-source
  deletions preserve the total count of sources. Indeed, a deletion that
  creates a source can be charged injectively to a vertex of indegree one
  for which the deleted vertex was the sole predecessor. Choose a stable
  deletion that preserves any given target, compare the two source vertices
  via card isomorphism, and recover their equal arcs to that target. When
  there is at most one eligible target, the source-deleted cards determine
  whether each surviving source has an outgoing arc; that already forces
  both neighborhoods to agree.

Finally, restore the deleted source by copying its surviving twin. The
indegree argument at order four uses the same recurrence above: at least
two sources leave at most two vertices in either the indegree-one or the
indegree-two class, which rules out either sign of a nonzero change.

## Acyclicity itself is recognizable from the deck

`DagRecognize.lean` verifies that if a DAG on at least four vertices has
the same vertex-deleted deck as an arbitrary digraph, that other digraph is
also acyclic. This is not reconstruction: the theorem recognizes acyclicity
but does not recover every DAG. The bound is sharp because the transitive
and cyclic triangles have identical decks.

At order at least five, the indegree distribution forces the comparison
graph to have a source. Deleting it gives an acyclic card, and adding the
source back cannot create a cycle. At order four, the two lowest vertices
in an original topological order have indegree at most one. If the comparison
graph had no sources, the deck recurrence would force the original to have
at least three vertices of indegree two, contradicting those two low vertices.

## Complete five-vertex DAG reconstruction

`DagFiveFinite.reconstruct_five` (Lean name `DagFive.reconstruct_five`) proves
the entire order-five case. A five-vertex acyclic digraph is determined up to
isomorphism by its full multiset of unlabeled vertex-deleted cards. The comparison
is an arbitrary Boolean adjacency relation on five vertices; it is not assumed
loopless or acyclic. The unrestricted conjecture at larger orders is not asserted.

The proof first uses the acyclicity-recognition theorem to topologically number
both graphs. A forward adjacency is then encoded by ten bits. A signature of a card
sums counts of vertices by their in/out degree pair and of arcs by the degree pairs
of both endpoints. These pooled counts are invariant under card isomorphism.
Their base-64 word is summed over all five cards and reduced modulo 65,521.
The proof does not assume the compression is collision-free. Instead, a Lean
checker verifies an explicit isomorphism from each of the 1,024 forward graphs
to the representative selected by its signature. Equal decks therefore imply
isomorphism to a common representative.

The table for four-vertex card signatures is itself checked on all 64 masks.
The eight block modules split the 1,024 certificate checks so each import can be
rebuilt independently. They use ordinary Lean `decide`, not `native_decide`
or untrusted computation. A generator may suggest witnesses, but no output of
that generator is trusted without kernel checking. A plain finite computation
for small digraphs is already known; see [McKay (2022)](https://ajc.maths.uq.edu.au/pdf/83/ajc_v83_p448.pdf).
This is a machine-checked formalization of order five, not a new unbounded solution.

## Exactly two four-vertex DAG reconstruction obstructions

`DagFourExact.collision_cases` classifies every pair in which a four-vertex
DAG has the same vertex-deletion multiset as another digraph. If the graphs
are not isomorphic, the pair is one of the following, up to relabeling and
swapping the two graphs:

1. A three-vertex transitive tournament with an outgoing edge from its sink
   to a fourth vertex, and its arc reversal.
2. A directed spanning path with an extra first-to-last edge, and the directed
   diamond.

`pair39` and `pair45` check that both pairs do have the same deck and that
neither pair is isomorphic. The mask convention assigns arc `i → j` the
bit `j(j-1)/2+i` for `i < j`, yielding pairs `(39,53)` and `(45,51)`.
The checked classification uses all 64 forward four-vertex adjacency masks
and a relabeling-invariant card signature. It applies even when the candidate
comparison is not assumed to be a DAG, since acyclicity is recognizable
from the deck at order four. The finite collisions are known from exhaustive
enumeration; this result formalizes the classification in Lean.

## Height-one digraphs with two emitting vertices

`DagTwoTails.reconstruct_two_tails_sharp` proves that a digraph with no
directed two-step walk and exactly two vertices that emit arcs is determined
by its full vertex-deletion deck from order four onward. The two vertices
can have unrelated outgoing neighborhoods. Isolated vertices are allowed,
and the comparison graph is arbitrary. Reversing all arcs gives the dual
two-receiving-vertex result. The in-fork and out-fork are a sharp
three-vertex obstruction.

For order at least five the deck gives the two positive outdegrees, up to
exchange, and the number of vertices of indegree two. These reconstruct the
four possible column types: adjacent to neither emitter, just the first,
just the second, or both. The lack of two-step walks is visible in the deck,
so each column type contributes the same adjacency rule in both graphs.
At order four the complete collision classification excludes both
obstructions for every digraph with no two-step walk, even without the
two-emitter assumption.

## Height-one reconstruction by common out-neighborhood counts

`DagTailIntersections` proves two further infinite cases at every order
at least four. In each, the original digraph has no directed two-step
walk, and every vertex that emits an arc has outdegree at least two:

- Any number of emitting vertices, provided their positive outdegrees
  are pairwise distinct.
- At most three emitting vertices, with no distinctness requirement.

The comparison graph is arbitrary. Arc reversal gives both corresponding
results for indegrees. At order four neither extra outdegree assumption is
needed: all height-one digraphs are reconstructible by the order-four
classification.

Since no positive outdegree is one, deleting a receiving or isolated vertex
does not change the set of vertices that emit arcs. The card matching
therefore aligns the emitting vertices by deleted index, and their degrees
agree. With distinct degrees, a card that deletes an emitter outside a
proper subset must fix every emitter in that subset; its common successor
count is preserved. With at most three emitters, a proper subset is either
a singleton or consists of all the emitters that survive a suitable deletion;
no distinction between equal degrees is needed. The full common successor
count is the number of vertices of indegree equal to the number of emitters.

A subset-sum inversion, verified by induction on inclusion, recovers the
number of vertices with each exact incoming neighborhood from those common
successor counts. Matching the vertices within each neighborhood class
extends the alignment to a graph isomorphism.

## Receiver signatures from the deletion deck

For a height-one digraph, count the vertices with outdegree at least j before and after deleting a vertex. The difference at a positive threshold j has two interpretations:

- If the deleted vertex is an emitter of outdegree d, the difference is 1 when j≤d and 0 otherwise.
- If it is a receiver or an isolated vertex, the difference is exactly the number of its predecessors of original outdegree j.

The original outdegree profile is already reconstructible, so the known emitter contributions can be removed from the histogram of these vectors. The remaining histogram gives the multiset of predecessor outdegrees at every receiving or isolated vertex, up to relabeling. Lean turns this into reconstruction whenever the positive outdegrees are pairwise distinct, **including when an emitter has outdegree one**. Reversal gives the corresponding indegree result. These are additional cases of MO-105613, not a resolution of the full conjecture.

[Receiver signature theorem](DagDegreeSignatures.lean) · [Reconstruction and reversal](DagDistinctDegreeReconstruction.lean)

The same deck infrastructure now also checks [directed Kelly counting](DagMotifDeck.lean): for any fixed directed motif on fewer vertices than the graph, the number of injective, not necessarily induced, embeddings is reconstructible. Every occurrence is counted once for each deletion outside its image.

## Arbitrary degree-one emitters and the complete three-emitter case

The distinct-degree criterion needs distinctness only among emitters with outdegree at least two. Match receivers with equal incoming degree signatures. Their first coordinates count the degree-one emitters attached to each receiver, and those emitters can be matched independently within each receiver's group. Higher-degree emitters are still identified by their degrees. This proves reconstruction for any number of degree-one emitters when the higher degrees are distinct.

Together with the earlier no-degree-one theorem, only one pattern remains for three or fewer emitters: two equal higher degrees and one degree-one emitter. Its unique receiver is identified by the first signature coordinate. The two equal emitters can be interchanged to align which of them points to that receiver. The signature also counts receivers shared by both equal-degree emitters, so all one-, two-, and three-emitter common successor counts agree. The checked subset inversion completes reconstruction.

**Theorem:** every loopless height-one digraph of order at least four with at most three emitters is reconstructible from its full vertex-deletion deck. The comparison digraph is arbitrary. The dual allows at most three receivers instead. The in-fork and out-fork show that the order threshold cannot be reduced.

[Arbitrary degree-one emitters](DagLeafTails.lean) · [Equal pair and one leaf](DagThreeTailPair.lean) · [Complete three-emitter theorem](DagThreeTailComplete.lean)

## A separating sink works beyond height one

Call a sink p separating if no predecessor of p has outdegree exactly one larger than a nonpredecessor's outdegree. This excludes a degree-one predecessor automatically, because p itself is a nonpredecessor of outdegree zero.

The threshold-one deletion signature characterizes a card deleting a sink with no degree-one predecessors: deleting an emitter would lose at least one positive outdegree, as would deleting the unique successor of a degree-one emitter. Thus a matching card deletes another sink, and the full signature matches the degree histogram of vertices pointing to the two deleted sinks.

Compare a retained vertex and its image in that card. If one pointed to the deleted sink and the other did not, their full outdegrees would differ by exactly one. The matched degree histograms of predecessors and nonpredecessors would then give a forbidden consecutive pair in the original graph. Since the deleted sinks emit nothing, restoring them now extends the card isomorphism.

Lean proves this for loopless digraphs on at least five vertices, or from four vertices for acyclic digraphs using the checked order-four obstruction classification. The dual criterion uses a separating source. In particular, every acyclic digraph of order at least four with only even outdegrees is reconstructible; there is no bound on its height or number of emitters.

[Separating-sink theorem](DagSeparatedSink.lean) · [Acyclic and even-degree corollaries](DagSeparatedSinkCorollaries.lean)

## Recovering both directions at a separating vertex

The deleted-vertex signature decomposes for every loopless digraph, not just height-one graphs. At each outdegree threshold, its difference is the indicator for the deleted vertex's own outdegree plus the number of its predecessors at that exact degree. The indegree signature has the dual interpretation. Either signature sums to the deleted vertex's total incident degree.

A vertex is safe in both directions if no predecessor has outdegree one more than a nonpredecessor's, and no successor has indegree one more than a nonsuccessor's. These conditions force the two signatures to vanish just above the vertex's original degrees. They bound the corresponding degrees at the matched card from above; equality of the sums forces both degrees to agree. Subtract the own-vertex contributions and use the degree-class reconstruction to restore every incoming and outgoing arc.

Thus one such vertex suffices in an arbitrary loopless digraph of order at least five, or an acyclic one of order at least four. This includes graphs whose occupied indegree values and occupied outdegree values each have no consecutive values, in particular graphs with all indegrees and outdegrees even. The checked proof does not assume acyclicity for the order-five statement.

[Signature decomposition](DagBiDegreeSignatures.lean) · [Two-direction reconstruction](DagBiSeparated.lean) · [Rank-independent and acyclic corollaries](DagBiSeparatedCorollaries.lean)

## Joint degree profile from the deck

For an oriented digraph, deleting another vertex either leaves a surviving vertex's degree pair unchanged or decreases exactly one coordinate. A vertex with full indegree a and outdegree b contributes to the summed card profiles at (a,b), (a−1,b) and (a,b−1), with multiplicities n−a−b, a and b respectively, where n is the order of a card.

If no vertex is adjacent to every other vertex, all full-degree pairs with coordinate sum at least n are absent. This condition is recognizable from the undirected shadow deck. Starting at that zero boundary, the three-term recurrence uniquely recovers every joint degree count. The theorem applies to acyclic digraphs on at least five vertices under the same no-universal-adjacency hypothesis. It recovers the profile, not necessarily the full digraph.

[Deletion transform and recurrence](DagJointDegree.lean) · [Joint-profile reconstruction](DagJointDegreeRecover.lean)

## Balanced oriented digraphs

An oriented digraph has no loops or pairs of opposite arcs. It is balanced if every vertex has equal indegree and outdegree.

The proof first shows that balance is recognizable from the deck, even when a vertex is adjacent to every other vertex. Sum the squared difference of outdegree and indegree over each card. The result equals the sum of full squared differences multiplied by n−2, plus the sum of full incident degrees, where n is the order of a card. The latter sum is determined by the deck, so the full sum of squares is determined too.

Once both graphs are known to be balanced and oriented, use any matched card. A surviving vertex has card imbalance +1 if the deleted vertex pointed to it, −1 if it pointed to the deleted vertex, and zero if they were nonadjacent. The card isomorphism therefore extends uniquely to the deleted vertex.

**Theorem:** every balanced oriented digraph on at least five vertices is reconstructible from its complete vertex-deletion deck, even against an arbitrary comparison digraph. Acyclicity and even degrees are not required.

[Recognition and reconstruction](DagBalanced.lean)

## Separating joint degree pairs

For a retained vertex of card degree pair (i,j), the full pair can only be (i,j), (i+1,j), or (i,j+1) in an oriented digraph. Suppose at most one of these three pairs occurs in the full graph, for every (i,j). Whenever the joint profile is reconstructible, the card pair then identifies both incident-arc losses. Consequently a single matched card extends to an isomorphism.

Lean proves the criterion for oriented digraphs without universal adjacency, including DAGs. One sufficient condition is that distinct full imbalances (outdegree minus indegree) differ by at least three. In particular, it suffices that all imbalances have the same residue modulo three. Unlike the separate coordinate-gap criterion, this can hold even when there are consecutive indegrees and consecutive outdegrees.

[Joint separation and an imbalance corollary](DagJointSeparated.lean)

## One repeated higher emitter degree

Consider a height-one digraph with two emitters of the same outdegree d>1, with all other outdegrees greater than one distinct. There may be arbitrarily many degree-one emitters. Assume deleting a degree-d emitter can be distinguished from deleting a receiver by the outdegree threshold signature. In particular, this holds when some positive degree at most d is absent.

Delete one of the two equal-degree emitters. At each receiver the remaining equal-degree predecessor is a single labeled bit. The full deck also determines the histogram of the sum of the two predecessor bits, within each class defined by the other predecessor-degree counts. These two histograms determine the joint bit histogram: a sum of two forces both bits on, a sum of zero forces both off, and the surviving-bit count splits the two mixed types. Thus the original receiver sets can be matched with the two equal-degree emitters distinguished. The degree-one emitters are then matched within their receiver classes.

[Two-bit histogram lemma](DagTwoBitHistogram.lean) · [Distinguished deletion and receiver refinement](DagRepeatedPair.lean) · [Reconstruction and degree-gap corollary](DagRepeatedPairRestore.lean)

A missing positive **indegree** at most d also makes the deletion distinguishable. A receiver deletion that matched the degree-d emitter would have to remove an indegree-d receiver. Its indegree threshold signature there includes every threshold through d, whereas deleting an emitter cannot contribute at an unoccupied indegree. This gives a second criterion, even when all outdegrees from one through d occur.

[Indegree-gap corollary](DagRepeatedPairDualGap.lean)

## Complete reconstruction at order six

**Theorem.** A directed acyclic graph on six vertices is determined up to isomorphism by its complete vertex-deletion deck. The comparison digraph is not assumed acyclic; that property is recovered from the deck first.

In topological order there are 15 possible arcs and hence 32,768 masks. A deck invariant is calculated from the six card invariants by summing fixed integer scores modulo a fixed modulus. The proof does not assume that this fingerprint is collision-free. For every mask, Lean checks an explicit permutation and its inverse to the representative decoded from that fingerprint. Thus if two masks have the same deck, they have the same representative and are isomorphic. Lean also verifies every entry of the five-vertex card-score cache used to speed the calculations.

An untrusted offline generator produced the tables and found 5,984 distinct representatives. The theorem itself depends only on propext, Classical.choice and Quot.sound. It does not rely on native computation or an external enumeration result. This settles the six-vertex case of MO-105613, not the unrestricted conjecture.

[Final theorem](DagSixFinite.lean) · [Deck invariant](DagSixBase.lean) · [Certificate checks](DagSixEval.lean) · [Replay script](check-six.sh)

Replay with Lean 4.33.1 and an already built matching Mathlib checkout:

```sh
bash check-six.sh /path/to/mathlib
```

To regenerate the optional data tables independently, compile [the witness generator](dag-six-generate.cpp), pass it an output data file, then run [the packing script](dag-six-pack.py) with that input and a temporary output directory. No generated file needs to be trusted for replay.

## Balanced digraphs with pairs of opposite arcs

Balance is recognizable from the deck even when pairs of opposite arcs are allowed. When a vertex is deleted, an opposite pair changes indegree and outdegree together and does not change the imbalance. The squared-imbalance formula therefore has the same leading factor as before, with total incident degree corrected by subtracting twice the reciprocal degree. The reciprocal graph also has a reconstructible deck, so the correction is determined by the original cards.

Once balance is known, the imbalance at a retained vertex determines any one-way arc lost. A zero imbalance leaves only a choice between no incident arc and a pair of opposite arcs. This proves reconstruction on at least five vertices if the reciprocal graph has any of the following properties:

- A vertex with no reciprocal neighbor.
- All reciprocal degrees even.
- A degree-separating vertex, in the sense of the earlier single-card criterion.

The comparison digraph can be arbitrary. The theorem does not impose acyclicity and does not assume all directed degrees are even.

[General squared-imbalance identity](DagMixedBalance.lean) · [Reconstruction with reciprocal arcs](DagMixedBalancedReconstruction.lean)

## Balanced loopless digraphs at order four

`DagMixedFourFinite.reconstruct_four` proves that every balanced loopless digraph on four vertices is determined up to isomorphism by its full vertex-deletion deck, against arbitrary comparison digraphs. Here balanced means equal indegree and outdegree at each vertex. The comparison graph is first shown loopless and balanced; no such hypothesis is imposed on it. The balance-recognition proof in `DagMixedFourBase.lean` applies to all orders at least four. The threshold is sharp: the directed triangle and the transitive tournament have the same deletion deck, but only the directed triangle is balanced (`DagMixedBalanceSharp.lean`).

The finite proof covers all 4,096 loopless adjacency masks. Each balanced mask has an explicitly checked forward and inverse relabeling to a representative indexed by its deck key. The checks verify the relabelings and arc preservation in Lean; no trust is placed in the tables. Build `DagArcCount`, `DagMixedFourBase`, `DagMixedFourData`, `DagMixedFourChecks00` through `DagMixedFourChecks15`, and `DagMixedFourFinite` in that order on top of the existing DAG modules. The final axiom audit is `[propext, Classical.choice, Quot.sound]`.

## At most two sources with more than one outgoing arc

`DagTwoHigh.reconstruct_at_most_two` and its transpose dual give unrestricted-order reconstruction of loopless digraphs of height one: for orders at least four, if at most two vertices have outdegree at least two, the full vertex-deletion deck determines the digraph up to isomorphism. There is no bound on the number of degree-one sources, and the comparison digraph is arbitrary. The transpose dual imposes the corresponding indegree hypothesis instead.

Distinct higher outdegrees use the head signatures. If both heavy sources have the same degree greater than two, the missing outdegree two identifies their deletion cards. The new proof handles both sources of degree two: a common target leaves at most one exclusive target per source; disjoint target pairs with uniform leaf counts need no alignment; otherwise deleting a target with a non-unit count of degree-one predecessors identifies the one heavy source left intact and preserves that source's target leaf counts (`DagTwoHighCards.lean`). Lean checks all branches in `DagTwoHighComplete.lean` with the three standard axioms.

## Three-way degree histograms and color-based reconstruction

For a finite alphabet of adjacency colors, each vertex has a vector of color counts. A vertex deletion either leaves this vector alone or subtracts one from one coordinate. For a graph on n+1 vertices, if every vertex has a non-neighbor, the histogram of full vectors follows by descending on total degree: the coefficient of a vector x is n−sum(x), and only the vectors obtained by adding one in a single coordinate contribute to its count in the cards. `DagColoredDegree.lean` and `DagColoredHistogram.lean` formalize the generic transform and its inversion. For directed graphs this recovers the joint counts of outgoing-only, incoming-only, and reciprocal neighbors, not just three marginal degree distributions.

A deletion card suffices to restore the deleted arcs if the allowed one-coordinate changes to full degree vectors identify the missing arc type. For example, a constant additive characteristic works if its four changes (including zero for non-adjacency) are distinct. These criteria are checked in `DagColoredDecode.lean` and `DagColoredDigraph.lean`.

For balanced digraphs where every vertex has a non-neighbor, `DagColoredDigraph.reconstruct_balanced_strata` proves reconstruction if no two vertices of the same one-way degree have consecutive reciprocal degrees. This allows both even and odd reciprocal degrees in different strata. `DagColoredExample.lean` checks an eight-vertex example: a directed square, reciprocal diagonals, and one reciprocal leaf at each square vertex. It has no reciprocal isolate, not all reciprocal degrees are even, and no vertex separates reciprocal degrees by the earlier criterion. All results use only the standard kernel axioms and impose no structural hypothesis on the comparison graph.

## Disconnected digraphs and complete reciprocal joins

`DagDisconnected.reconstruct` proves that every weakly disconnected digraph on at least three vertices is reconstructible from its full vertex-deletion deck. The comparison digraph is arbitrary; neither looplessness nor acyclicity is assumed. Weak connectivity ignores orientation, and loops are preserved in the reconstructed directed graph.

Two ingredients suffice. `DagKelly.kelly` recovers the exact number of induced copies of each proper digraph by double counting its surviving cards. For weakly connected patterns, `DagKelly.from_connected_counts` reconstructs the digraph from all of these counts by removing a largest weak component, matching it by a copy of the same order, and subtracting its contribution. `DagDisconnected.disconnected_deck` recognizes disconnectedness: a weakly connected digraph has at least two weakly connected cards by deleting leaves of a spanning tree, whereas two connected cards of a graph on at least three vertices overlap and would make it weakly connected. The two-vertex threshold is sharp (`DagDisconnectedSharp.lean`).

`DagReciprocalJoin.reconstruct_reciprocal_join` also proves reconstruction when the vertices split into two nonempty parts joined by every arc in both directions across the cut. The equivariant operation that swaps reciprocal pairs with nonedges, keeps one-way arcs, and preserves loops reduces this case to weak disconnection. All these results are kernel-audited with standard axioms.

## Reconstruction from a cut patterned by loop labels

`DagLoopSwitch.lean` proves a strict extension of weak disconnection and reciprocal joins. Give each vertex the Boolean label indicating whether it has a loop. Suppose a cut into two nonempty parts has no one-way cross arcs, and whether each cross pair is reciprocal or empty follows one symmetric rule on its two labels. Then the digraph, of order at least three, is determined by its deletion deck against any comparison digraph. No assumption is made about arcs within the two parts.

Apply the reciprocal-pair/nonedge swap only to pairs selected by the rule, preserving loops and one-way arcs. This is an involution that commutes with deletion and isomorphism, and the patterned cut becomes empty after switching. The proof uses the already checked reconstruction of weakly disconnected digraphs. Constant false and constant true recover the disconnected and reciprocal-join cases. A checked example is a bidirected four-vertex path with loops on its first two vertices: both the original and the uniform swap are connected, but swapping only equal-label pairs disconnects it.

The stronger `DagOrderedLoopSwitch.lean` drops the requirement that cross arcs be symmetric. Use any Boolean rule on the ordered pair of loop labels, and XOR it with each off-diagonal arc. Loops are unchanged, so applying the same rule twice is the identity. A cut whose two cross-arc directions each follow the rule becomes an empty cut. Lean checks the general theorem and a three-vertex example with a one-way arc across every nontrivial cut, which is outside the symmetric criterion.

## Order-seven certificate replay

**Complete:** the [full order-seven reconstruction](#full-order-seven-reconstruction) is kernel-checked. The earlier pilot and prefix checks are retained below as reproducible smaller targets.

The seven-vertex toolchain is being checked separately from the six-vertex theorem. There are 2,097,152 forward masks on seven vertices. The optional generator groups them by a deck invariant and proposes an isomorphism to a representative for each mask. As a numerical check it produced 243,668 representative keys. This is not a Lean theorem for all seven-vertex DAGs.

[The pilot theorem](DagSevenPilotCheck.lean) checks a consecutive slice of 128 forward masks, starting at `0x1af000`. Lean checks the six-vertex card scores against their definitions, both directions of the proposed relabelings, and every adjacency entry. The proof gives an isomorphism to a representative decoded from the mathematical deck key, not merely from an unchecked table. It depends only on the standard kernel axioms. The [generator](dag-seven-generate.cpp) and [pilot packer](dag-seven-preview.py) can regenerate the proposed data; neither is trusted by the proof.

[Local-minimum reduction](DagSevenLocalMinimum.lean) removes the need to check every forward mask directly. Swapping consecutive positions with no arc between them preserves the forward order and the full deletion deck. If the swap reduces the mask, induction applies. Only masks with no decreasing such swap require certificate checks. In a separate numerical count, that is 323,142 of the 2,097,152 masks. This count is diagnostic; the reduction theorem does not depend on it.

[McKay's computational catalogue](https://users.cecs.anu.edu.au/~bdm/data/digraphs.html) already records the seven-vertex reconstruction result and the count of seven-vertex DAGs. The goal here is independent Lean replay, not a new order-seven census.

[Bitwise local-minimum checks](DagSevenFastMinimum.lean) prove that compact mask operations have exactly the prescribed adjacent-swap action on all seven-vertex adjacency entries. The [full packer](dag-seven-pack.py) emits compressed tag, bucket and permutation tables; [tag-check](dag-seven-tag-checks.py) and [coverage-check](dag-seven-replay-checks.py) generators emit the corresponding Lean obligations in bounded blocks. The [compact-table pilot](DagSevenReplayPilot.lean) checks a second 32-mask slice beginning at `0x1ac200`, using witness group 107. These are replay infrastructure and checked pilots; they do not assert completion of all blocks.

[Factored certificate replay](DagSevenForcedReplay.lean) checks the chosen representative once per candidate, then verifies a two-sided permutation and every arc separately. [The soundness theorem](DagSevenForcedSound.lean) shows that a successful replay on all local minima suffices to reconstruct every seven-vertex DAG, even against an arbitrary comparison digraph. Lean first recognizes acyclicity from the deck, then brings both digraphs into topological order. This theorem uses only the standard axioms; the full replay below discharges its finite premise. The [shard generator](dag-seven-forced-checks.py) emits bounded 256-mask obligations for that premise.

### Replay the first 65,536 masks

Lean has checked the first contiguous interval `0 ≤ mask < 65,536` of the factored replay. The checked theorem `DagSeven.first_slice_iso` identifies each local minimum in that interval with the representative of its mathematical deck key. It uses only `propext`, `Classical.choice`, and `Quot.sound`. This remains a slice, not the full order-seven result.

Generate the candidate data and the Lean files, then use Lean 4.33.1 from an already built matching Mathlib checkout:

```sh
repo=/absolute/path/to/maths/dag-reconstruction
work="$(mktemp -d)"
c++ -O3 -std=c++17 "$repo/dag-seven-generate.cpp" -o "$work/generate"
"$work/generate" "$work/cert.bin"
python3 "$repo/dag-seven-pack.py" "$work/cert.bin" "$work/lean" --group 0
python3 "$repo/dag-seven-tag-checks.py" "$work/lean"
python3 "$repo/dag-seven-forced-checks.py" "$work/cert.bin" "$work/lean" --end 256
python3 "$repo/dag-seven-forced-assembly.py" "$work/lean"
lake env python3 "$repo/check-seven.py" "$work/lean" DagSevenForcedFirstSlice
```

For the full replay, omit `--end 256` and target `DagSevenForcedAll`. That route assembles 8,192 checked blocks in bounded fan-in groups; all 8,192 blocks and the final assembly have passed the strict replay.

The checked contiguous slice now extends through all `0 ≤ mask < 262,144`, exactly one eighth of the mask space. To reproduce the larger slice, use `--end 1024` in the same generation recipe and target `DagSevenForcedFirstEighth`. Lean's final `first_eighth_iso` theorem uses only the standard axioms. The full 2,097,152-mask replay is separate and is not asserted here.

The checked contiguous slice now extends through all `0 ≤ mask < 524,288`, exactly one quarter of the mask space. To reproduce it, use `--end 2048` in the same generation recipe and target `DagSevenForcedFirstQuarter`. Lean's final `first_quarter_iso` theorem uses only the standard axioms. The full 2,097,152-mask replay is documented below.

The checked contiguous slice now extends through all `0 ≤ mask < 786,432`,
exactly three eighths of the mask space. To reproduce it, pass `--end 3072`
instead of `--end 256`, keep the assembly step, and also run
`python3 "$repo/dag-seven-forced-prefix.py" "$work/lean" 12`.
The replay target is `DagSevenForcedPrefix12`. Its final theorem
`DagSeven.Prefix12.iso` uses only the standard axioms. The full
2,097,152-mask replay is documented separately below.

The checked contiguous slice now extends through all `0 ≤ mask < 1,048,576`,
exactly half the mask space. In the same recipe, use `--end 4096`, run
`python3 "$repo/dag-seven-forced-prefix.py" "$work/lean" 16`, and target
`DagSevenForcedPrefix16`. Lean's final `DagSeven.Prefix16.iso` theorem uses
only the standard axioms. This is still a prefix, not the full order-seven
reconstruction theorem.

The checked contiguous slice now extends through all `0 ≤ mask < 1,310,720`,
exactly five eighths of the mask space. In the same recipe, use `--end 5120`,
run `python3 "$repo/dag-seven-forced-prefix.py" "$work/lean" 20`, and target
`DagSevenForcedPrefix20`. Its final theorem `DagSeven.Prefix20.iso` uses only
the standard axioms. The full order-seven reconstruction theorem requires
the separate 8,192-block replay.

The checked contiguous slice now extends through all `0 ≤ mask < 1,572,864`,
exactly three quarters of the mask space. In the same recipe, use
`--end 6144`, run `python3 "$repo/dag-seven-forced-prefix.py" "$work/lean" 24`,
and target `DagSevenForcedPrefix24`. The final `DagSeven.Prefix24.iso`
theorem uses only the standard axioms. The remaining blocks and the final
full reconstruction theorem are separate.

### Full order-seven reconstruction

The final target `DagSevenForcedAll` checks all 8,192 blocks, covering
all 2,097,152 forward masks, and proves [`DagSeven.reconstruct_seven_checked`](DagSevenForcedAll.lean).
A seven-vertex DAG is determined up to isomorphism by its multiset of
unlabeled one-vertex deletions, even if the comparison digraph is not
assumed acyclic. In Lean, the target theorem has the following form:

```lean
theorem reconstruct_seven_checked {G H : DagPathSquare.Graph 7}
    (d : DagPathSquare.SameDeck G H) (g : WellFounded (fun i j => G i j = true)) :
    DagPathSquare.Iso G H
```

The strict replay used Lean 4.33.1 with the matching Mathlib checkout.
The final theorem uses only `propext`, `Classical.choice`, and
`Quot.sound`. Independently regenerated sources matched all 9,505 local
dependencies of the final replay. The binary certificate generated
in that run had SHA-256
`a7cbc3c59f83ae9ddcff35d56c817313e8f6c5122eb4f3cfc7a7109d303e5589`.
Neither the generator nor its output is assumed correct by the theorem;
the Lean checks establish the certificate's soundness and coverage.

To reproduce, use the commands above without `--end 256` and set the
final target to `DagSevenForcedAll`. This is an independently
kernel-checked replay of the known order-seven result in
[McKay's catalogue](https://users.cecs.anu.edu.au/~bdm/data/digraphs.html),
not a claim about arbitrary orders.

## Order eight: literature boundary

[McKay’s exhaustive order-eight computation](DagEightPriorWork.md) already
implies the full order-eight DAG result. Our [dense Lean theorem](DagEightFour.md)
and [sparse Lean theorem](DagSparseArcReconstruct.md) are independent formal
verification of their stated cases, not new mathematical settlements of
those finite orders. The full order-eight theorem has not yet been replayed
in Lean here.

Independent Lean coverage at order eight now includes [zero through seven
arcs](DagEightTree.md), [24 through 28 arcs](DagEightFour.md), and the
23-arc cases with [three sources or sinks](DagEightThreeSinks.md) or
[at least two of each](DagEightTwoExtrema.md). The latter two leave only
the source/sink count pairs (1,1), (1,2), and (2,1) at 23 arcs. The
[universal-emitter theorem](DagUniversalEmitter.md) is a separate
arbitrary-order result for height-one digraphs.
