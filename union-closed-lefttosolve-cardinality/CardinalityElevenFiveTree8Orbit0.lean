import CardinalityElevenFiveTree8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree8Wires0_0, orbitChoiceValid fiveTree8Shape fiveTree8Fix0 259 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree8Wires0_1, orbitChoiceValid fiveTree8Shape fiveTree8Fix0 259 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveTree8Wires0_2, orbitChoiceValid fiveTree8Shape fiveTree8Fix0 259 q := by decide +kernel
private theorem ok3 : ∀ q ∈ fiveTree8Wires0_3, orbitChoiceValid fiveTree8Shape fiveTree8Fix0 259 q := by decide +kernel
private theorem ok4 : ∀ q ∈ fiveTree8Wires0_4, orbitChoiceValid fiveTree8Shape fiveTree8Fix0 259 q := by decide +kernel

theorem fiveTree8OrbitOK0 : ∀ q ∈ fiveTree8Wires0, orbitChoiceValid fiveTree8Shape fiveTree8Fix0 259 q := by
  intro q h
  simp only [fiveTree8Wires0, List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h

end UnionClosedBoundary.FiniteMask
