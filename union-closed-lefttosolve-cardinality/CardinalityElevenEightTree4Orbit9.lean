import CardinalityElevenEightTree4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree4Wires9_0, orbitChoiceSorted eightTree4Shape eightTree4Fix9 519 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree4Wires9_0, orbitChoiceValid eightTree4Shape eightTree4Fix9 519 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ eightTree4Wires9_1, orbitChoiceSorted eightTree4Shape eightTree4Fix9 519 q := by decide +kernel
private theorem ok1 : ∀ q ∈ eightTree4Wires9_1, orbitChoiceValid eightTree4Shape eightTree4Fix9 519 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ eightTree4Wires9_2, orbitChoiceSorted eightTree4Shape eightTree4Fix9 519 q := by decide +kernel
private theorem ok2 : ∀ q ∈ eightTree4Wires9_2, orbitChoiceValid eightTree4Shape eightTree4Fix9 519 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ eightTree4Wires9_3, orbitChoiceSorted eightTree4Shape eightTree4Fix9 519 q := by decide +kernel
private theorem ok3 : ∀ q ∈ eightTree4Wires9_3, orbitChoiceValid eightTree4Shape eightTree4Fix9 519 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ eightTree4Wires9_4, orbitChoiceSorted eightTree4Shape eightTree4Fix9 519 q := by decide +kernel
private theorem ok4 : ∀ q ∈ eightTree4Wires9_4, orbitChoiceValid eightTree4Shape eightTree4Fix9 519 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)
private theorem fast5 : ∀ q ∈ eightTree4Wires9_5, orbitChoiceSorted eightTree4Shape eightTree4Fix9 519 q := by decide +kernel
private theorem ok5 : ∀ q ∈ eightTree4Wires9_5, orbitChoiceValid eightTree4Shape eightTree4Fix9 519 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast5 q h)

theorem eightTree4OrbitOK9 : ∀ q ∈ eightTree4Wires9, orbitChoiceValid eightTree4Shape eightTree4Fix9 519 q := by
  intro q h
  simp only [eightTree4Wires9, List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h

end UnionClosedBoundary.FiniteMask
