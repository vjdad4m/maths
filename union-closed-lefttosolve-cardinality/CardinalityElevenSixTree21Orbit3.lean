import CardinalityElevenSixTree21Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree21Wires3_0, orbitChoiceSorted sixTree21Shape sixTree21Fix3 193 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree21Wires3_0, orbitChoiceValid sixTree21Shape sixTree21Fix3 193 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sixTree21OrbitOK3 : ∀ q ∈ sixTree21Wires3, orbitChoiceValid sixTree21Shape sixTree21Fix3 193 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
