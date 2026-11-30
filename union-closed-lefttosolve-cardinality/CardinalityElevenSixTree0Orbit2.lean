import CardinalityElevenSixTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree0Wires2_0, orbitChoiceSorted sixTree0Shape sixTree0Fix2 193 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree0Wires2_0, orbitChoiceValid sixTree0Shape sixTree0Fix2 193 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sixTree0OrbitOK2 : ∀ q ∈ sixTree0Wires2, orbitChoiceValid sixTree0Shape sixTree0Fix2 193 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
