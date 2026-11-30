import CardinalityElevenFiveTree23Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree23Wires0_0, orbitChoiceValid fiveTree23Shape fiveTree23Fix0 35 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree23Wires0_1, orbitChoiceValid fiveTree23Shape fiveTree23Fix0 35 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveTree23Wires0_2, orbitChoiceValid fiveTree23Shape fiveTree23Fix0 35 q := by decide +kernel

theorem fiveTree23OrbitOK0 : ∀ q ∈ fiveTree23Wires0, orbitChoiceValid fiveTree23Shape fiveTree23Fix0 35 q := by
  intro q h
  simp only [fiveTree23Wires0, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
