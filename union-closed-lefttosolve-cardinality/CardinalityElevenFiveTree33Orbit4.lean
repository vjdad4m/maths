import CardinalityElevenFiveTree33Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree33Wires4_0, orbitChoiceValid fiveTree33Shape fiveTree33Fix4 208 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree33Wires4_1, orbitChoiceValid fiveTree33Shape fiveTree33Fix4 208 q := by decide +kernel

theorem fiveTree33OrbitOK4 : ∀ q ∈ fiveTree33Wires4, orbitChoiceValid fiveTree33Shape fiveTree33Fix4 208 q := by
  intro q h
  simp only [fiveTree33Wires4, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
