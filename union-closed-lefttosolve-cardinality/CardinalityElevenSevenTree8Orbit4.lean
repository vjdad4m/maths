import CardinalityElevenSevenTree8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree8Wires4_0, orbitChoiceSorted sevenTree8Shape sevenTree8Fix4 1537 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree8Wires4_0, orbitChoiceValid sevenTree8Shape sevenTree8Fix4 1537 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sevenTree8OrbitOK4 : ∀ q ∈ sevenTree8Wires4, orbitChoiceValid sevenTree8Shape sevenTree8Fix4 1537 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
