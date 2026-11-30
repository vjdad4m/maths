import CardinalityElevenEightTree5Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree5Wires0_0, orbitChoiceSorted eightTree5Shape eightTree5Fix0 67 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree5Wires0_0, orbitChoiceValid eightTree5Shape eightTree5Fix0 67 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ eightTree5Wires0_1, orbitChoiceSorted eightTree5Shape eightTree5Fix0 67 q := by decide +kernel
private theorem ok1 : ∀ q ∈ eightTree5Wires0_1, orbitChoiceValid eightTree5Shape eightTree5Fix0 67 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ eightTree5Wires0_2, orbitChoiceSorted eightTree5Shape eightTree5Fix0 67 q := by decide +kernel
private theorem ok2 : ∀ q ∈ eightTree5Wires0_2, orbitChoiceValid eightTree5Shape eightTree5Fix0 67 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ eightTree5Wires0_3, orbitChoiceSorted eightTree5Shape eightTree5Fix0 67 q := by decide +kernel
private theorem ok3 : ∀ q ∈ eightTree5Wires0_3, orbitChoiceValid eightTree5Shape eightTree5Fix0 67 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ eightTree5Wires0_4, orbitChoiceSorted eightTree5Shape eightTree5Fix0 67 q := by decide +kernel
private theorem ok4 : ∀ q ∈ eightTree5Wires0_4, orbitChoiceValid eightTree5Shape eightTree5Fix0 67 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)

theorem eightTree5OrbitOK0 : ∀ q ∈ eightTree5Wires0, orbitChoiceValid eightTree5Shape eightTree5Fix0 67 q := by
  intro q h
  simp only [eightTree5Wires0, List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h

end UnionClosedBoundary.FiniteMask
