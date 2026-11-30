import CardinalityElevenFiveTree35Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveTree35Wires10_0, orbitChoiceValid fiveTree35Shape fiveTree35Fix10 401 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree35Wires10_1, orbitChoiceValid fiveTree35Shape fiveTree35Fix10 401 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveTree35Wires10_2, orbitChoiceValid fiveTree35Shape fiveTree35Fix10 401 q := by decide +kernel
private theorem ok3 : ∀ q ∈ fiveTree35Wires10_3, orbitChoiceValid fiveTree35Shape fiveTree35Fix10 401 q := by decide +kernel
private theorem ok4 : ∀ q ∈ fiveTree35Wires10_4, orbitChoiceValid fiveTree35Shape fiveTree35Fix10 401 q := by decide +kernel
private theorem ok5 : ∀ q ∈ fiveTree35Wires10_5, orbitChoiceValid fiveTree35Shape fiveTree35Fix10 401 q := by decide +kernel

theorem fiveTree35OrbitOK10 : ∀ q ∈ fiveTree35Wires10, orbitChoiceValid fiveTree35Shape fiveTree35Fix10 401 q := by
  intro q h
  simp only [fiveTree35Wires10, List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h

end UnionClosedBoundary.FiniteMask
