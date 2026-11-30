import CardinalityElevenSixTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree6Wires4_0, orbitChoiceSorted sixTree6Shape sixTree6Fix4 448 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree6Wires4_0, orbitChoiceValid sixTree6Shape sixTree6Fix4 448 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sixTree6OrbitOK4 : ∀ q ∈ sixTree6Wires4, orbitChoiceValid sixTree6Shape sixTree6Fix4 448 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
