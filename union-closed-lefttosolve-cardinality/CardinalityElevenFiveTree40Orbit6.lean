import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree40Wires6_0, orbitChoiceValid fiveTree40Shape fiveTree40Fix6 168 q := by decide +kernel

theorem fiveTree40OrbitOK6 : ∀ q ∈ fiveTree40Wires6, orbitChoiceValid fiveTree40Shape fiveTree40Fix6 168 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
