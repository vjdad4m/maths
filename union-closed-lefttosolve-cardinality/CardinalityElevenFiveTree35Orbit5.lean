import CardinalityElevenFiveTree35Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree35Wires5_0, orbitChoiceValid fiveTree35Shape fiveTree35Fix5 896 q := by decide +kernel

theorem fiveTree35OrbitOK5 : ∀ q ∈ fiveTree35Wires5, orbitChoiceValid fiveTree35Shape fiveTree35Fix5 896 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
