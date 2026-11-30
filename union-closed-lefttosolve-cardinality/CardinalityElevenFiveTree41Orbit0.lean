import CardinalityElevenFiveTree41Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree41Wires0_0, orbitChoiceValid fiveTree41Shape fiveTree41Fix0 289 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree41Wires0_1, orbitChoiceValid fiveTree41Shape fiveTree41Fix0 289 q := by decide +kernel

theorem fiveTree41OrbitOK0 : ∀ q ∈ fiveTree41Wires0, orbitChoiceValid fiveTree41Shape fiveTree41Fix0 289 q := by
  intro q h
  simp only [fiveTree41Wires0, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
