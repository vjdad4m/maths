import CardinalityElevenFiveTree35Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree35Wires6_0, orbitChoiceValid fiveTree35Shape fiveTree35Fix6 176 q := by decide +kernel

theorem fiveTree35OrbitOK6 : ∀ q ∈ fiveTree35Wires6, orbitChoiceValid fiveTree35Shape fiveTree35Fix6 176 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
