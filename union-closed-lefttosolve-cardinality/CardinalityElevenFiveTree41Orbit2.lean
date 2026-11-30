import CardinalityElevenFiveTree41Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree41Wires2_0, orbitChoiceValid fiveTree41Shape fiveTree41Fix2 296 q := by decide +kernel

theorem fiveTree41OrbitOK2 : ∀ q ∈ fiveTree41Wires2, orbitChoiceValid fiveTree41Shape fiveTree41Fix2 296 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
