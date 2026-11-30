import CardinalityElevenFiveTree36Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree36Wires14_0, orbitChoiceValid fiveTree36Shape fiveTree36Fix14 35 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree36Wires14_1, orbitChoiceValid fiveTree36Shape fiveTree36Fix14 35 q := by decide +kernel

theorem fiveTree36OrbitOK14 : ∀ q ∈ fiveTree36Wires14, orbitChoiceValid fiveTree36Shape fiveTree36Fix14 35 q := by
  intro q h
  simp only [fiveTree36Wires14, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
