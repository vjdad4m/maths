import CardinalityElevenFiveTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree6Wires11_0, orbitChoiceValid fiveTree6Shape fiveTree6Fix11 268 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree6Wires11_1, orbitChoiceValid fiveTree6Shape fiveTree6Fix11 268 q := by decide +kernel

theorem fiveTree6OrbitOK11 : ∀ q ∈ fiveTree6Wires11, orbitChoiceValid fiveTree6Shape fiveTree6Fix11 268 q := by
  intro q h
  simp only [fiveTree6Wires11, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
