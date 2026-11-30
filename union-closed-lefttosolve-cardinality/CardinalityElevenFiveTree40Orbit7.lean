import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree40Wires7_0, orbitChoiceValid fiveTree40Shape fiveTree40Fix7 896 q := by decide +kernel

theorem fiveTree40OrbitOK7 : ∀ q ∈ fiveTree40Wires7, orbitChoiceValid fiveTree40Shape fiveTree40Fix7 896 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
