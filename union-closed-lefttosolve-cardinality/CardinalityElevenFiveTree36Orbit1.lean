import CardinalityElevenFiveTree36Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree36Wires1_0, orbitChoiceValid fiveTree36Shape fiveTree36Fix1 19 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree36Wires1_1, orbitChoiceValid fiveTree36Shape fiveTree36Fix1 19 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveTree36Wires1_2, orbitChoiceValid fiveTree36Shape fiveTree36Fix1 19 q := by decide +kernel

theorem fiveTree36OrbitOK1 : ∀ q ∈ fiveTree36Wires1, orbitChoiceValid fiveTree36Shape fiveTree36Fix1 19 q := by
  intro q h
  simp only [fiveTree36Wires1, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
