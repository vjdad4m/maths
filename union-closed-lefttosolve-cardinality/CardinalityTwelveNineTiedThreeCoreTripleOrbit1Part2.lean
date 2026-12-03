import CardinalityTwelveNineTiedThreeCoreTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires1_2, orbitChoiceSorted cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix1 56 b := by
  decide +kernel

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK1Part2 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires1_2, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix1 56 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
