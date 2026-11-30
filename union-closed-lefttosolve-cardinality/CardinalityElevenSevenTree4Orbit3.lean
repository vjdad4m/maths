import CardinalityElevenSevenTree4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree4Wires3_0, orbitChoiceSorted sevenTree4Shape sevenTree4Fix3 193 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree4Wires3_0, orbitChoiceValid sevenTree4Shape sevenTree4Fix3 193 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sevenTree4OrbitOK3 : ∀ q ∈ sevenTree4Wires3, orbitChoiceValid sevenTree4Shape sevenTree4Fix3 193 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
