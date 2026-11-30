import CardinalityOrbitSortedCheck
import CardinalityElevenFiveTree33Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveTree33Wires9_0, orbitChoiceSorted fiveTree33Shape fiveTree33Fix9 449 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveTree33Wires9_0, orbitChoiceValid fiveTree33Shape fiveTree33Fix9 449 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ fiveTree33Wires9_1, orbitChoiceSorted fiveTree33Shape fiveTree33Fix9 449 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveTree33Wires9_1, orbitChoiceValid fiveTree33Shape fiveTree33Fix9 449 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ fiveTree33Wires9_2, orbitChoiceSorted fiveTree33Shape fiveTree33Fix9 449 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveTree33Wires9_2, orbitChoiceValid fiveTree33Shape fiveTree33Fix9 449 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ fiveTree33Wires9_3, orbitChoiceSorted fiveTree33Shape fiveTree33Fix9 449 q := by decide +kernel
private theorem ok3 : ∀ q ∈ fiveTree33Wires9_3, orbitChoiceValid fiveTree33Shape fiveTree33Fix9 449 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ fiveTree33Wires9_4, orbitChoiceSorted fiveTree33Shape fiveTree33Fix9 449 q := by decide +kernel
private theorem ok4 : ∀ q ∈ fiveTree33Wires9_4, orbitChoiceValid fiveTree33Shape fiveTree33Fix9 449 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)

theorem fiveTree33OrbitOK9 : ∀ q ∈ fiveTree33Wires9, orbitChoiceValid fiveTree33Shape fiveTree33Fix9 449 q := by
  intro q h
  simp only [fiveTree33Wires9, List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h

end UnionClosedBoundary.FiniteMask
