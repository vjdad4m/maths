import CardinalityElevenFiveTree36Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree36Wires4_0, orbitChoiceValid fiveTree36Shape fiveTree36Fix4 112 q := by decide +kernel

theorem fiveTree36OrbitOK4 : ∀ q ∈ fiveTree36Wires4, orbitChoiceValid fiveTree36Shape fiveTree36Fix4 112 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
