import CardinalityElevenSixTree12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree12Wires19_0, orbitChoiceSorted sixTree12Shape sixTree12Fix19 140 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree12Wires19_0, orbitChoiceValid sixTree12Shape sixTree12Fix19 140 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sixTree12OrbitOK19 : ∀ q ∈ sixTree12Wires19, orbitChoiceValid sixTree12Shape sixTree12Fix19 140 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
