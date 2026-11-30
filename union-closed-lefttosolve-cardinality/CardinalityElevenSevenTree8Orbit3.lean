import CardinalityElevenSevenTree8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree8Wires3_0, orbitChoiceSorted sevenTree8Shape sevenTree8Fix3 321 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree8Wires3_0, orbitChoiceValid sevenTree8Shape sevenTree8Fix3 321 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sevenTree8OrbitOK3 : ∀ q ∈ sevenTree8Wires3, orbitChoiceValid sevenTree8Shape sevenTree8Fix3 321 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
