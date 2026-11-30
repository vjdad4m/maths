import CardinalityElevenFiveTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree6Wires10_0, orbitChoiceValid fiveTree6Shape fiveTree6Fix10 261 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree6Wires10_1, orbitChoiceValid fiveTree6Shape fiveTree6Fix10 261 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveTree6Wires10_2, orbitChoiceValid fiveTree6Shape fiveTree6Fix10 261 q := by decide +kernel

theorem fiveTree6OrbitOK10 : ∀ q ∈ fiveTree6Wires10, orbitChoiceValid fiveTree6Shape fiveTree6Fix10 261 q := by
  intro q h
  simp only [fiveTree6Wires10, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
