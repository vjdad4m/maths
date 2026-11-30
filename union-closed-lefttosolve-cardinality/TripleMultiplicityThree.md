# Generating systems of rank and point multiplicity at most three

The cardinality-weighted union-closed inequality holds when all
generators have size at most three and each point belongs to at most
three generators. This is a complete arbitrary-order result for that
class; the generating system must use at least one point.

Singletons and pairs already yield witnesses. If every point occurs
at most twice, the [multiplicity-two theorem](TripleMultiplicityTwo.md)
applies. Otherwise select the three triples containing a point of
multiplicity three. Any point they all share is private to the three,
since its occurrences are already exhausted.

Deleting the selected common point leaves three distinct pairs.
Up to relabeling these pairs form a triangle, a three-edge path,
a three-edge star, a two-edge path and a disjoint edge, or three
disjoint edges. Each is a local module; all other points in the
selected triples can serve as gates to the exterior. The local
input family is union closed, even after fixing one exterior,
because it consists of traces of the union-closed family generated
by all the other generators.

For each of the five modules the weighted and ordinary aggregates
over the local support are nonnegative. The weighted aggregates
use sparse credit transports. In three shapes the ordinary budget
also uses closure of the input traces: after branching on at most
three local inputs, a known trace can be joined to any activated
trace. This provides extra valid credit moves. Each leaf checks the
source deficits, destination capacities, and permitted moves. The
kernel checks the certificates without an external solver, added
axioms, or a search over ambient ground sets.

- Relabeling by counts of the seven intersection regions:
  `CardinalityThreeGeneratorProfiles.lean`.
- Classification of the five shapes:
  `CardinalityThreeCommonShapes.lean`.
- Conditional credit law:
  `CardinalityClosedMaskTransport.lean`.
- The local results:
  `CardinalityCommonShapeLocalLaws.lean` and its data dependencies.
- Main theorem:
  `cardinalityWeighted_generated_rank_three_multiplicity_three`
  in `CardinalityThreeCommonModule.lean`.

The unrestricted conjecture remains open.
