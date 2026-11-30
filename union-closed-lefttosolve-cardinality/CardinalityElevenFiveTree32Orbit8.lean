import CardinalityElevenFiveTree32Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree32Wires8_0, orbitChoiceValid fiveTree32Shape fiveTree32Fix8 1600 q := by decide +kernel

theorem fiveTree32OrbitOK8 : ∀ q ∈ fiveTree32Wires8, orbitChoiceValid fiveTree32Shape fiveTree32Fix8 1600 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
