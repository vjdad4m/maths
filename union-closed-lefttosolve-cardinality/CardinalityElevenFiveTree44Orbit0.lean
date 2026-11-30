import CardinalityElevenFiveTree44Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree44Wires0_0, orbitChoiceValid fiveTree44Shape fiveTree44Fix0 261 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree44Wires0_1, orbitChoiceValid fiveTree44Shape fiveTree44Fix0 261 q := by decide +kernel

theorem fiveTree44OrbitOK0 : ∀ q ∈ fiveTree44Wires0, orbitChoiceValid fiveTree44Shape fiveTree44Fix0 261 q := by
  intro q h
  simp only [fiveTree44Wires0, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
