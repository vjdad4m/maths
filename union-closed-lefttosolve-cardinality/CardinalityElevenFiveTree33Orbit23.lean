import CardinalityElevenFiveTree33Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree33Wires23_0, orbitChoiceValid fiveTree33Shape fiveTree33Fix23 148 q := by decide +kernel

theorem fiveTree33OrbitOK23 : ∀ q ∈ fiveTree33Wires23, orbitChoiceValid fiveTree33Shape fiveTree33Fix23 148 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
