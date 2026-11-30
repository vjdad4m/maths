import CardinalityElevenSixTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree6Wires3_0, orbitChoiceSorted sixTree6Shape sixTree6Fix3 97 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree6Wires3_0, orbitChoiceValid sixTree6Shape sixTree6Fix3 97 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sixTree6OrbitOK3 : ∀ q ∈ sixTree6Wires3, orbitChoiceValid sixTree6Shape sixTree6Fix3 97 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
