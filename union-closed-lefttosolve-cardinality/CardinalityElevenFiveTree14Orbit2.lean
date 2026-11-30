import CardinalityElevenFiveTree14Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree14Wires2_0, orbitChoiceValid fiveTree14Shape fiveTree14Fix2 769 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree14Wires2_1, orbitChoiceValid fiveTree14Shape fiveTree14Fix2 769 q := by decide +kernel

theorem fiveTree14OrbitOK2 : ∀ q ∈ fiveTree14Wires2, orbitChoiceValid fiveTree14Shape fiveTree14Fix2 769 q := by
  intro q h
  simp only [fiveTree14Wires2, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
