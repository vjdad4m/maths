import CardinalityElevenFiveTree22Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree22Wires2_0, orbitChoiceValid fiveTree22Shape fiveTree22Fix2 1057 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree22Wires2_1, orbitChoiceValid fiveTree22Shape fiveTree22Fix2 1057 q := by decide +kernel

theorem fiveTree22OrbitOK2 : ∀ q ∈ fiveTree22Wires2, orbitChoiceValid fiveTree22Shape fiveTree22Fix2 1057 q := by
  intro q h
  simp only [fiveTree22Wires2, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
