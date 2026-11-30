import CardinalityElevenEightTree1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree1Wires0_0, orbitChoiceSorted eightTree1Shape eightTree1Fix0 7 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree1Wires0_0, orbitChoiceValid eightTree1Shape eightTree1Fix0 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ eightTree1Wires0_1, orbitChoiceSorted eightTree1Shape eightTree1Fix0 7 q := by decide +kernel
private theorem ok1 : ∀ q ∈ eightTree1Wires0_1, orbitChoiceValid eightTree1Shape eightTree1Fix0 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ eightTree1Wires0_2, orbitChoiceSorted eightTree1Shape eightTree1Fix0 7 q := by decide +kernel
private theorem ok2 : ∀ q ∈ eightTree1Wires0_2, orbitChoiceValid eightTree1Shape eightTree1Fix0 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ eightTree1Wires0_3, orbitChoiceSorted eightTree1Shape eightTree1Fix0 7 q := by decide +kernel
private theorem ok3 : ∀ q ∈ eightTree1Wires0_3, orbitChoiceValid eightTree1Shape eightTree1Fix0 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ eightTree1Wires0_4, orbitChoiceSorted eightTree1Shape eightTree1Fix0 7 q := by decide +kernel
private theorem ok4 : ∀ q ∈ eightTree1Wires0_4, orbitChoiceValid eightTree1Shape eightTree1Fix0 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)
private theorem fast5 : ∀ q ∈ eightTree1Wires0_5, orbitChoiceSorted eightTree1Shape eightTree1Fix0 7 q := by decide +kernel
private theorem ok5 : ∀ q ∈ eightTree1Wires0_5, orbitChoiceValid eightTree1Shape eightTree1Fix0 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast5 q h)
private theorem fast6 : ∀ q ∈ eightTree1Wires0_6, orbitChoiceSorted eightTree1Shape eightTree1Fix0 7 q := by decide +kernel
private theorem ok6 : ∀ q ∈ eightTree1Wires0_6, orbitChoiceValid eightTree1Shape eightTree1Fix0 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast6 q h)
private theorem fast7 : ∀ q ∈ eightTree1Wires0_7, orbitChoiceSorted eightTree1Shape eightTree1Fix0 7 q := by decide +kernel
private theorem ok7 : ∀ q ∈ eightTree1Wires0_7, orbitChoiceValid eightTree1Shape eightTree1Fix0 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast7 q h)

theorem eightTree1OrbitOK0 : ∀ q ∈ eightTree1Wires0, orbitChoiceValid eightTree1Shape eightTree1Fix0 7 q := by
  intro q h
  simp only [eightTree1Wires0, List.mem_append] at h
  rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h
  · exact ok6 q h
  · exact ok7 q h

end UnionClosedBoundary.FiniteMask
