import CardinalityElevenFiveTree32Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree32Wires6_0, orbitChoiceValid fiveTree32Shape fiveTree32Fix6 1537 q := by decide +kernel

theorem fiveTree32OrbitOK6 : ∀ q ∈ fiveTree32Wires6, orbitChoiceValid fiveTree32Shape fiveTree32Fix6 1537 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
