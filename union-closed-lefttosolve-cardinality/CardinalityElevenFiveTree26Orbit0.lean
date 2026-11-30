import CardinalityElevenFiveTree26Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree26Wires0_0, orbitChoiceValid fiveTree26Shape fiveTree26Fix0 19 q := by decide +kernel

theorem fiveTree26OrbitOK0 : ∀ q ∈ fiveTree26Wires0, orbitChoiceValid fiveTree26Shape fiveTree26Fix0 19 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
