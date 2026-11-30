import CardinalityElevenSixTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree2Wires3_0, orbitChoiceSorted sixTree2Shape sixTree2Fix3 1792 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree2Wires3_0, orbitChoiceValid sixTree2Shape sixTree2Fix3 1792 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sixTree2OrbitOK3 : ∀ q ∈ sixTree2Wires3, orbitChoiceValid sixTree2Shape sixTree2Fix3 1792 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
