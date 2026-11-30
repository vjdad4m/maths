import CardinalityElevenOnlyDisjointFivesData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenOnlyDisjointFivesWires6_2, orbitChoiceSorted cardinalityElevenOnlyDisjointFivesShape cardinalityElevenOnlyDisjointFivesFix6 296 b := by
  decide +kernel

theorem cardinalityElevenOnlyDisjointFivesOrbitOK6Part2 : ∀ b∈cardinalityElevenOnlyDisjointFivesWires6_2, orbitChoiceValid cardinalityElevenOnlyDisjointFivesShape cardinalityElevenOnlyDisjointFivesFix6 296 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
