import CardinalityElevenSixTree17Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree17Wires29_0, orbitChoiceSorted sixTree17Shape sixTree17Fix29 769 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree17Wires29_0, orbitChoiceValid sixTree17Shape sixTree17Fix29 769 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sixTree17OrbitOK29 : ∀ q ∈ sixTree17Wires29, orbitChoiceValid sixTree17Shape sixTree17Fix29 769 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
