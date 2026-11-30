import CardinalityElevenFiveTree32Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree32Wires0_0, orbitChoiceValid fiveTree32Shape fiveTree32Fix0 67 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree32Wires0_1, orbitChoiceValid fiveTree32Shape fiveTree32Fix0 67 q := by decide +kernel

theorem fiveTree32OrbitOK0 : ∀ q ∈ fiveTree32Wires0, orbitChoiceValid fiveTree32Shape fiveTree32Fix0 67 q := by
  intro q h
  simp only [fiveTree32Wires0, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
