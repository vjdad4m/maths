import CardinalityElevenSevenTree1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree1Wires2_0, orbitChoiceSorted sevenTree1Shape sevenTree1Fix2 1537 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree1Wires2_0, orbitChoiceValid sevenTree1Shape sevenTree1Fix2 1537 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sevenTree1OrbitOK2 : ∀ q ∈ sevenTree1Wires2, orbitChoiceValid sevenTree1Shape sevenTree1Fix2 1537 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
