import CardinalityElevenFiveTree33Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree33Wires1_0, orbitChoiceValid fiveTree33Shape fiveTree33Fix1 67 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree33Wires1_1, orbitChoiceValid fiveTree33Shape fiveTree33Fix1 67 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveTree33Wires1_2, orbitChoiceValid fiveTree33Shape fiveTree33Fix1 67 q := by decide +kernel

theorem fiveTree33OrbitOK1 : ∀ q ∈ fiveTree33Wires1, orbitChoiceValid fiveTree33Shape fiveTree33Fix1 67 q := by
  intro q h
  simp only [fiveTree33Wires1, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
