import CardinalityElevenFiveTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree0Wires2_0, orbitChoiceValid fiveTree0Shape fiveTree0Fix2 99 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree0Wires2_1, orbitChoiceValid fiveTree0Shape fiveTree0Fix2 99 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveTree0Wires2_2, orbitChoiceValid fiveTree0Shape fiveTree0Fix2 99 q := by decide +kernel
private theorem ok3 : ∀ q ∈ fiveTree0Wires2_3, orbitChoiceValid fiveTree0Shape fiveTree0Fix2 99 q := by decide +kernel
private theorem ok4 : ∀ q ∈ fiveTree0Wires2_4, orbitChoiceValid fiveTree0Shape fiveTree0Fix2 99 q := by decide +kernel

theorem fiveTree0OrbitOK2 : ∀ q ∈ fiveTree0Wires2, orbitChoiceValid fiveTree0Shape fiveTree0Fix2 99 q := by
  intro q h
  simp only [fiveTree0Wires2, List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h

end UnionClosedBoundary.FiniteMask
