import CardinalityElevenFiveTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree18Wires4_0, orbitChoiceValid fiveTree18Shape fiveTree18Fix4 416 q := by decide +kernel

theorem fiveTree18OrbitOK4 : ∀ q ∈ fiveTree18Wires4, orbitChoiceValid fiveTree18Shape fiveTree18Fix4 416 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
