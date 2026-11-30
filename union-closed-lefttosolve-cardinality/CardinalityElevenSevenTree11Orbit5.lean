import CardinalityElevenSevenTree11Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree11Wires5_0, orbitChoiceSorted sevenTree11Shape sevenTree11Fix5 161 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree11Wires5_0, orbitChoiceValid sevenTree11Shape sevenTree11Fix5 161 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sevenTree11OrbitOK5 : ∀ q ∈ sevenTree11Wires5, orbitChoiceValid sevenTree11Shape sevenTree11Fix5 161 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
