import CardinalityTwelveNineTiedThreeCoreTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires30_1, orbitChoiceSorted cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix30 98 b := by
  decide +kernel

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK30Part1 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires30_1, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix30 98 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
