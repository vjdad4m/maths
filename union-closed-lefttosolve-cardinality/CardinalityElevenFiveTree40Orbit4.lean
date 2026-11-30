import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree40Wires4_0, orbitChoiceValid fiveTree40Shape fiveTree40Fix4 13 q := by decide +kernel

theorem fiveTree40OrbitOK4 : ∀ q ∈ fiveTree40Wires4, orbitChoiceValid fiveTree40Shape fiveTree40Fix4 13 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
