import CardinalityElevenSevenTree8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree8Wires5_0, orbitChoiceSorted sevenTree8Shape sevenTree8Fix5 352 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree8Wires5_0, orbitChoiceValid sevenTree8Shape sevenTree8Fix5 352 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sevenTree8OrbitOK5 : ∀ q ∈ sevenTree8Wires5, orbitChoiceValid sevenTree8Shape sevenTree8Fix5 352 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
