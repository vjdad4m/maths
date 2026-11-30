import CardinalityElevenFiveTree32Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree32Wires7_0, orbitChoiceValid fiveTree32Shape fiveTree32Fix7 208 q := by decide +kernel

theorem fiveTree32OrbitOK7 : ∀ q ∈ fiveTree32Wires7, orbitChoiceValid fiveTree32Shape fiveTree32Fix7 208 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
