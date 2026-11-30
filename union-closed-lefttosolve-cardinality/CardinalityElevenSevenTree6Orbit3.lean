import CardinalityElevenSevenTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree6Wires3_0, orbitChoiceSorted sevenTree6Shape sevenTree6Fix3 1537 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree6Wires3_0, orbitChoiceValid sevenTree6Shape sevenTree6Fix3 1537 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sevenTree6OrbitOK3 : ∀ q ∈ sevenTree6Wires3, orbitChoiceValid sevenTree6Shape sevenTree6Fix3 1537 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
