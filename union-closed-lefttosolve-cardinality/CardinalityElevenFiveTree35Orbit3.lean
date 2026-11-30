import CardinalityElevenFiveTree35Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree35Wires3_0, orbitChoiceValid fiveTree35Shape fiveTree35Fix3 400 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree35Wires3_1, orbitChoiceValid fiveTree35Shape fiveTree35Fix3 400 q := by decide +kernel

theorem fiveTree35OrbitOK3 : ∀ q ∈ fiveTree35Wires3, orbitChoiceValid fiveTree35Shape fiveTree35Fix3 400 q := by
  intro q h
  simp only [fiveTree35Wires3, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
