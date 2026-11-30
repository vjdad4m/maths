import CardinalityElevenFiveTree33Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree33Wires29_0, orbitChoiceValid fiveTree33Shape fiveTree33Fix29 770 q := by decide +kernel

theorem fiveTree33OrbitOK29 : ∀ q ∈ fiveTree33Wires29, orbitChoiceValid fiveTree33Shape fiveTree33Fix29 770 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
