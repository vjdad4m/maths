import CardinalityElevenSixTree17Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree17Wires8_0, orbitChoiceSorted sixTree17Shape sixTree17Fix8 176 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree17Wires8_0, orbitChoiceValid sixTree17Shape sixTree17Fix8 176 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sixTree17OrbitOK8 : ∀ q ∈ sixTree17Wires8, orbitChoiceValid sixTree17Shape sixTree17Fix8 176 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
