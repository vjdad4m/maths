import CardinalityElevenEightTree4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree4Wires2_0, orbitChoiceSorted eightTree4Shape eightTree4Fix2 131 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree4Wires2_0, orbitChoiceValid eightTree4Shape eightTree4Fix2 131 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ eightTree4Wires2_1, orbitChoiceSorted eightTree4Shape eightTree4Fix2 131 q := by decide +kernel
private theorem ok1 : ∀ q ∈ eightTree4Wires2_1, orbitChoiceValid eightTree4Shape eightTree4Fix2 131 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ eightTree4Wires2_2, orbitChoiceSorted eightTree4Shape eightTree4Fix2 131 q := by decide +kernel
private theorem ok2 : ∀ q ∈ eightTree4Wires2_2, orbitChoiceValid eightTree4Shape eightTree4Fix2 131 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)

theorem eightTree4OrbitOK2 : ∀ q ∈ eightTree4Wires2, orbitChoiceValid eightTree4Shape eightTree4Fix2 131 q := by
  intro q h
  simp only [eightTree4Wires2, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
