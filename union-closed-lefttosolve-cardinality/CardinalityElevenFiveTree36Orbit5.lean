import CardinalityElevenFiveTree36Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree36Wires5_0, orbitChoiceValid fiveTree36Shape fiveTree36Fix5 7 q := by decide +kernel

theorem fiveTree36OrbitOK5 : ∀ q ∈ fiveTree36Wires5, orbitChoiceValid fiveTree36Shape fiveTree36Fix5 7 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
