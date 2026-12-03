import CardinalityTwelveNineTiedThreeCoreTripleData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires18_3, orbitChoiceSorted cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix18 201 b := by
  decide +kernel

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK18Part3 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires18_3, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix18 201 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
