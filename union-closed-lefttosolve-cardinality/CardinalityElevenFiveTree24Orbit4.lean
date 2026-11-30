import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree24Wires4_0, orbitChoiceValid fiveTree24Shape fiveTree24Fix4 224 q := by decide +kernel

theorem fiveTree24OrbitOK4 : ∀ q ∈ fiveTree24Wires4, orbitChoiceValid fiveTree24Shape fiveTree24Fix4 224 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
