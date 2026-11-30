import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree24Wires3_0, orbitChoiceValid fiveTree24Shape fiveTree24Fix3 1537 q := by decide +kernel

theorem fiveTree24OrbitOK3 : ∀ q ∈ fiveTree24Wires3, orbitChoiceValid fiveTree24Shape fiveTree24Fix3 1537 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
