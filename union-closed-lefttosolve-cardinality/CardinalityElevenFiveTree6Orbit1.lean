import CardinalityElevenFiveTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree6Wires1_0, orbitChoiceValid fiveTree6Shape fiveTree6Fix1 385 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree6Wires1_1, orbitChoiceValid fiveTree6Shape fiveTree6Fix1 385 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveTree6Wires1_2, orbitChoiceValid fiveTree6Shape fiveTree6Fix1 385 q := by decide +kernel
private theorem ok3 : ∀ q ∈ fiveTree6Wires1_3, orbitChoiceValid fiveTree6Shape fiveTree6Fix1 385 q := by decide +kernel
private theorem ok4 : ∀ q ∈ fiveTree6Wires1_4, orbitChoiceValid fiveTree6Shape fiveTree6Fix1 385 q := by decide +kernel

theorem fiveTree6OrbitOK1 : ∀ q ∈ fiveTree6Wires1, orbitChoiceValid fiveTree6Shape fiveTree6Fix1 385 q := by
  intro q h
  simp only [fiveTree6Wires1, List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h

end UnionClosedBoundary.FiniteMask
