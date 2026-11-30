import CardinalityElevenFiveTree32Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree32Wires3_0, orbitChoiceValid fiveTree32Shape fiveTree32Fix3 19 q := by decide +kernel

theorem fiveTree32OrbitOK3 : ∀ q ∈ fiveTree32Wires3, orbitChoiceValid fiveTree32Shape fiveTree32Fix3 19 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
