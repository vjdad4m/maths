import CardinalityElevenFiveTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree18Wires2_0, orbitChoiceValid fiveTree18Shape fiveTree18Fix2 7 q := by decide +kernel

theorem fiveTree18OrbitOK2 : ∀ q ∈ fiveTree18Wires2, orbitChoiceValid fiveTree18Shape fiveTree18Fix2 7 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
