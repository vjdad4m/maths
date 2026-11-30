import CardinalityElevenSixTree16Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree16Wires4_0, orbitChoiceSorted sixTree16Shape sixTree16Fix4 49 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree16Wires4_0, orbitChoiceValid sixTree16Shape sixTree16Fix4 49 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sixTree16OrbitOK4 : ∀ q ∈ sixTree16Wires4, orbitChoiceValid sixTree16Shape sixTree16Fix4 49 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
