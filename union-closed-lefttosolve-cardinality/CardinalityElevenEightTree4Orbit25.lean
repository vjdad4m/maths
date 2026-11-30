import CardinalityElevenEightTree4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree4Wires25_0, orbitChoiceSorted eightTree4Shape eightTree4Fix25 137 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree4Wires25_0, orbitChoiceValid eightTree4Shape eightTree4Fix25 137 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ eightTree4Wires25_1, orbitChoiceSorted eightTree4Shape eightTree4Fix25 137 q := by decide +kernel
private theorem ok1 : ∀ q ∈ eightTree4Wires25_1, orbitChoiceValid eightTree4Shape eightTree4Fix25 137 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem eightTree4OrbitOK25 : ∀ q ∈ eightTree4Wires25, orbitChoiceValid eightTree4Shape eightTree4Fix25 137 q := by
  intro q h
  simp only [eightTree4Wires25, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
