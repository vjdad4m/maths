import CardinalityElevenSixTree20Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree20Wires6_0, orbitChoiceSorted sixTree20Shape sixTree20Fix6 784 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree20Wires6_0, orbitChoiceValid sixTree20Shape sixTree20Fix6 784 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sixTree20OrbitOK6 : ∀ q ∈ sixTree20Wires6, orbitChoiceValid sixTree20Shape sixTree20Fix6 784 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
