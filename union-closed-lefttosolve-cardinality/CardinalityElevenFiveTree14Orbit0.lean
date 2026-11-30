import CardinalityElevenFiveTree14Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree14Wires0_0, orbitChoiceValid fiveTree14Shape fiveTree14Fix0 259 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree14Wires0_1, orbitChoiceValid fiveTree14Shape fiveTree14Fix0 259 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveTree14Wires0_2, orbitChoiceValid fiveTree14Shape fiveTree14Fix0 259 q := by decide +kernel

theorem fiveTree14OrbitOK0 : ∀ q ∈ fiveTree14Wires0, orbitChoiceValid fiveTree14Shape fiveTree14Fix0 259 q := by
  intro q h
  simp only [fiveTree14Wires0, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
