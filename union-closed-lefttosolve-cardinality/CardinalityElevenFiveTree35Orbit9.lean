import CardinalityElevenFiveTree35Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree35Wires9_0, orbitChoiceValid fiveTree35Shape fiveTree35Fix9 56 q := by decide +kernel

theorem fiveTree35OrbitOK9 : ∀ q ∈ fiveTree35Wires9, orbitChoiceValid fiveTree35Shape fiveTree35Fix9 56 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
