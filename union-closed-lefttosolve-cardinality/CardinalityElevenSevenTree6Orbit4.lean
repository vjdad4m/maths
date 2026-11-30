import CardinalityElevenSevenTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree6Wires4_0, orbitChoiceSorted sevenTree6Shape sevenTree6Fix4 1664 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree6Wires4_0, orbitChoiceValid sevenTree6Shape sevenTree6Fix4 1664 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sevenTree6OrbitOK4 : ∀ q ∈ sevenTree6Wires4, orbitChoiceValid sevenTree6Shape sevenTree6Fix4 1664 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
