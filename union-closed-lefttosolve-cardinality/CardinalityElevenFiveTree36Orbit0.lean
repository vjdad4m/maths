import CardinalityElevenFiveTree36Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree36Wires0_0, orbitChoiceValid fiveTree36Shape fiveTree36Fix0 273 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree36Wires0_1, orbitChoiceValid fiveTree36Shape fiveTree36Fix0 273 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveTree36Wires0_2, orbitChoiceValid fiveTree36Shape fiveTree36Fix0 273 q := by decide +kernel
private theorem ok3 : ∀ q ∈ fiveTree36Wires0_3, orbitChoiceValid fiveTree36Shape fiveTree36Fix0 273 q := by decide +kernel

theorem fiveTree36OrbitOK0 : ∀ q ∈ fiveTree36Wires0, orbitChoiceValid fiveTree36Shape fiveTree36Fix0 273 q := by
  intro q h
  simp only [fiveTree36Wires0, List.mem_append] at h
  rcases h with (((h|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h

end UnionClosedBoundary.FiniteMask
