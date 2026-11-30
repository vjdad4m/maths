import CardinalityElevenSevenTree11Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree11Wires7_0, orbitChoiceSorted sevenTree11Shape sevenTree11Fix7 560 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree11Wires7_0, orbitChoiceValid sevenTree11Shape sevenTree11Fix7 560 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sevenTree11OrbitOK7 : ∀ q ∈ sevenTree11Wires7, orbitChoiceValid sevenTree11Shape sevenTree11Fix7 560 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
