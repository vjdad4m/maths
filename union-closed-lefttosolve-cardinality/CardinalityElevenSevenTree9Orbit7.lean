import CardinalityElevenSevenTree9Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree9Wires7_0, orbitChoiceSorted sevenTree9Shape sevenTree9Fix7 832 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree9Wires7_0, orbitChoiceValid sevenTree9Shape sevenTree9Fix7 832 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sevenTree9OrbitOK7 : ∀ q ∈ sevenTree9Wires7, orbitChoiceValid sevenTree9Shape sevenTree9Fix7 832 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
