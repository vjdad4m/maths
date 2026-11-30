import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree24Wires27_0, orbitChoiceValid fiveTree24Shape fiveTree24Fix27 76 q := by decide +kernel

theorem fiveTree24OrbitOK27 : ∀ q ∈ fiveTree24Wires27, orbitChoiceValid fiveTree24Shape fiveTree24Fix27 76 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
