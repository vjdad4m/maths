import CardinalityElevenFiveTree41Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree41Wires7_0, orbitChoiceValid fiveTree41Shape fiveTree41Fix7 776 q := by decide +kernel

theorem fiveTree41OrbitOK7 : ∀ q ∈ fiveTree41Wires7, orbitChoiceValid fiveTree41Shape fiveTree41Fix7 776 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
