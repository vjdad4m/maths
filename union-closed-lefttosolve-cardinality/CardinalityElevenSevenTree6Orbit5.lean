import CardinalityElevenSevenTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree6Wires5_0, orbitChoiceSorted sevenTree6Shape sevenTree6Fix5 448 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree6Wires5_0, orbitChoiceValid sevenTree6Shape sevenTree6Fix5 448 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sevenTree6OrbitOK5 : ∀ q ∈ sevenTree6Wires5, orbitChoiceValid sevenTree6Shape sevenTree6Fix5 448 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
