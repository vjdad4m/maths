import CardinalityElevenFiveTree34Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree34Wires2_0, orbitChoiceValid fiveTree34Shape fiveTree34Fix2 49 q := by decide +kernel

theorem fiveTree34OrbitOK2 : ∀ q ∈ fiveTree34Wires2, orbitChoiceValid fiveTree34Shape fiveTree34Fix2 49 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
