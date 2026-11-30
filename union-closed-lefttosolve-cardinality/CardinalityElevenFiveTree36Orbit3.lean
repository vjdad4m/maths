import CardinalityElevenFiveTree36Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree36Wires3_0, orbitChoiceValid fiveTree36Shape fiveTree36Fix3 304 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree36Wires3_1, orbitChoiceValid fiveTree36Shape fiveTree36Fix3 304 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveTree36Wires3_2, orbitChoiceValid fiveTree36Shape fiveTree36Fix3 304 q := by decide +kernel

theorem fiveTree36OrbitOK3 : ∀ q ∈ fiveTree36Wires3, orbitChoiceValid fiveTree36Shape fiveTree36Fix3 304 q := by
  intro q h
  simp only [fiveTree36Wires3, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
