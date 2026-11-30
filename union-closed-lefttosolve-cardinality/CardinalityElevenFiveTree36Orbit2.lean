import CardinalityElevenFiveTree36Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree36Wires2_0, orbitChoiceValid fiveTree36Shape fiveTree36Fix2 49 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree36Wires2_1, orbitChoiceValid fiveTree36Shape fiveTree36Fix2 49 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveTree36Wires2_2, orbitChoiceValid fiveTree36Shape fiveTree36Fix2 49 q := by decide +kernel

theorem fiveTree36OrbitOK2 : ∀ q ∈ fiveTree36Wires2, orbitChoiceValid fiveTree36Shape fiveTree36Fix2 49 q := by
  intro q h
  simp only [fiveTree36Wires2, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
