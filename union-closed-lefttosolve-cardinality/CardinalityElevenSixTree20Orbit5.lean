import CardinalityElevenSixTree20Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree20Wires5_0, orbitChoiceSorted sixTree20Shape sixTree20Fix5 280 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree20Wires5_0, orbitChoiceValid sixTree20Shape sixTree20Fix5 280 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sixTree20OrbitOK5 : ∀ q ∈ sixTree20Wires5, orbitChoiceValid sixTree20Shape sixTree20Fix5 280 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
