import CardinalityElevenSixTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree18Wires5_0, orbitChoiceSorted sixTree18Shape sixTree18Fix5 7 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree18Wires5_0, orbitChoiceValid sixTree18Shape sixTree18Fix5 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sixTree18OrbitOK5 : ∀ q ∈ sixTree18Wires5, orbitChoiceValid sixTree18Shape sixTree18Fix5 7 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
