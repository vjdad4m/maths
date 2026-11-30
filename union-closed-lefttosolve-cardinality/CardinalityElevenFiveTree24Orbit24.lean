import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree24Wires24_0, orbitChoiceValid fiveTree24Shape fiveTree24Fix24 193 q := by decide +kernel

theorem fiveTree24OrbitOK24 : ∀ q ∈ fiveTree24Wires24, orbitChoiceValid fiveTree24Shape fiveTree24Fix24 193 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
