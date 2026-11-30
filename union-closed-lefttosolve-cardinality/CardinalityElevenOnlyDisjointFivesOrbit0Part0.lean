import CardinalityElevenOnlyDisjointFivesData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenOnlyDisjointFivesWires0_0, orbitChoiceSorted cardinalityElevenOnlyDisjointFivesShape cardinalityElevenOnlyDisjointFivesFix0 992 b := by
  decide +kernel

theorem cardinalityElevenOnlyDisjointFivesOrbitOK0Part0 : ∀ b∈cardinalityElevenOnlyDisjointFivesWires0_0, orbitChoiceValid cardinalityElevenOnlyDisjointFivesShape cardinalityElevenOnlyDisjointFivesFix0 992 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
