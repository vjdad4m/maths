import CardinalityElevenSevenTree11Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree11Wires6_0, orbitChoiceSorted sevenTree11Shape sevenTree11Fix6 1537 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree11Wires6_0, orbitChoiceValid sevenTree11Shape sevenTree11Fix6 1537 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sevenTree11OrbitOK6 : ∀ q ∈ sevenTree11Wires6, orbitChoiceValid sevenTree11Shape sevenTree11Fix6 1537 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
