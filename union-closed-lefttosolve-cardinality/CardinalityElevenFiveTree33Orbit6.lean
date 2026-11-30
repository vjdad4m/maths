import CardinalityElevenFiveTree33Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree33Wires6_0, orbitChoiceValid fiveTree33Shape fiveTree33Fix6 19 q := by decide +kernel

theorem fiveTree33OrbitOK6 : ∀ q ∈ fiveTree33Wires6, orbitChoiceValid fiveTree33Shape fiveTree33Fix6 19 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
