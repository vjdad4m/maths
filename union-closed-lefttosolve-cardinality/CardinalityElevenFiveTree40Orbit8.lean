import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree40Wires8_0, orbitChoiceValid fiveTree40Shape fiveTree40Fix8 11 q := by decide +kernel

theorem fiveTree40OrbitOK8 : ∀ q ∈ fiveTree40Wires8, orbitChoiceValid fiveTree40Shape fiveTree40Fix8 11 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
