import CardinalityElevenFiveTree22Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree22Wires1_0, orbitChoiceValid fiveTree22Shape fiveTree22Fix1 97 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree22Wires1_1, orbitChoiceValid fiveTree22Shape fiveTree22Fix1 97 q := by decide +kernel

theorem fiveTree22OrbitOK1 : ∀ q ∈ fiveTree22Wires1, orbitChoiceValid fiveTree22Shape fiveTree22Fix1 97 q := by
  intro q h
  simp only [fiveTree22Wires1, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
