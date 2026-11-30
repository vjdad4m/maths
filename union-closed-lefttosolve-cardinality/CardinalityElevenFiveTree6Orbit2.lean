import CardinalityElevenFiveTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree6Wires2_0, orbitChoiceValid fiveTree6Shape fiveTree6Fix2 7 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree6Wires2_1, orbitChoiceValid fiveTree6Shape fiveTree6Fix2 7 q := by decide +kernel

theorem fiveTree6OrbitOK2 : ∀ q ∈ fiveTree6Wires2, orbitChoiceValid fiveTree6Shape fiveTree6Fix2 7 q := by
  intro q h
  simp only [fiveTree6Wires2, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
