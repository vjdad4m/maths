import CardinalityElevenSixTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree18Wires4_0, orbitChoiceSorted sixTree18Shape sixTree18Fix4 800 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree18Wires4_0, orbitChoiceValid sixTree18Shape sixTree18Fix4 800 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sixTree18OrbitOK4 : ∀ q ∈ sixTree18Wires4, orbitChoiceValid sixTree18Shape sixTree18Fix4 800 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
