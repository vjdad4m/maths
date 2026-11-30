import CardinalityElevenEightTree3Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree3Wires6_0, orbitChoiceSorted eightTree3Shape eightTree3Fix6 775 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree3Wires6_0, orbitChoiceValid eightTree3Shape eightTree3Fix6 775 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ eightTree3Wires6_1, orbitChoiceSorted eightTree3Shape eightTree3Fix6 775 q := by decide +kernel
private theorem ok1 : ∀ q ∈ eightTree3Wires6_1, orbitChoiceValid eightTree3Shape eightTree3Fix6 775 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ eightTree3Wires6_2, orbitChoiceSorted eightTree3Shape eightTree3Fix6 775 q := by decide +kernel
private theorem ok2 : ∀ q ∈ eightTree3Wires6_2, orbitChoiceValid eightTree3Shape eightTree3Fix6 775 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ eightTree3Wires6_3, orbitChoiceSorted eightTree3Shape eightTree3Fix6 775 q := by decide +kernel
private theorem ok3 : ∀ q ∈ eightTree3Wires6_3, orbitChoiceValid eightTree3Shape eightTree3Fix6 775 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ eightTree3Wires6_4, orbitChoiceSorted eightTree3Shape eightTree3Fix6 775 q := by decide +kernel
private theorem ok4 : ∀ q ∈ eightTree3Wires6_4, orbitChoiceValid eightTree3Shape eightTree3Fix6 775 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)
private theorem fast5 : ∀ q ∈ eightTree3Wires6_5, orbitChoiceSorted eightTree3Shape eightTree3Fix6 775 q := by decide +kernel
private theorem ok5 : ∀ q ∈ eightTree3Wires6_5, orbitChoiceValid eightTree3Shape eightTree3Fix6 775 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast5 q h)
private theorem fast6 : ∀ q ∈ eightTree3Wires6_6, orbitChoiceSorted eightTree3Shape eightTree3Fix6 775 q := by decide +kernel
private theorem ok6 : ∀ q ∈ eightTree3Wires6_6, orbitChoiceValid eightTree3Shape eightTree3Fix6 775 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast6 q h)
private theorem fast7 : ∀ q ∈ eightTree3Wires6_7, orbitChoiceSorted eightTree3Shape eightTree3Fix6 775 q := by decide +kernel
private theorem ok7 : ∀ q ∈ eightTree3Wires6_7, orbitChoiceValid eightTree3Shape eightTree3Fix6 775 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast7 q h)
private theorem fast8 : ∀ q ∈ eightTree3Wires6_8, orbitChoiceSorted eightTree3Shape eightTree3Fix6 775 q := by decide +kernel
private theorem ok8 : ∀ q ∈ eightTree3Wires6_8, orbitChoiceValid eightTree3Shape eightTree3Fix6 775 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast8 q h)
private theorem fast9 : ∀ q ∈ eightTree3Wires6_9, orbitChoiceSorted eightTree3Shape eightTree3Fix6 775 q := by decide +kernel
private theorem ok9 : ∀ q ∈ eightTree3Wires6_9, orbitChoiceValid eightTree3Shape eightTree3Fix6 775 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast9 q h)
private theorem fast10 : ∀ q ∈ eightTree3Wires6_10, orbitChoiceSorted eightTree3Shape eightTree3Fix6 775 q := by decide +kernel
private theorem ok10 : ∀ q ∈ eightTree3Wires6_10, orbitChoiceValid eightTree3Shape eightTree3Fix6 775 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast10 q h)
private theorem fast11 : ∀ q ∈ eightTree3Wires6_11, orbitChoiceSorted eightTree3Shape eightTree3Fix6 775 q := by decide +kernel
private theorem ok11 : ∀ q ∈ eightTree3Wires6_11, orbitChoiceValid eightTree3Shape eightTree3Fix6 775 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast11 q h)
private theorem fast12 : ∀ q ∈ eightTree3Wires6_12, orbitChoiceSorted eightTree3Shape eightTree3Fix6 775 q := by decide +kernel
private theorem ok12 : ∀ q ∈ eightTree3Wires6_12, orbitChoiceValid eightTree3Shape eightTree3Fix6 775 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast12 q h)
private theorem fast13 : ∀ q ∈ eightTree3Wires6_13, orbitChoiceSorted eightTree3Shape eightTree3Fix6 775 q := by decide +kernel
private theorem ok13 : ∀ q ∈ eightTree3Wires6_13, orbitChoiceValid eightTree3Shape eightTree3Fix6 775 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast13 q h)
private theorem fast14 : ∀ q ∈ eightTree3Wires6_14, orbitChoiceSorted eightTree3Shape eightTree3Fix6 775 q := by decide +kernel
private theorem ok14 : ∀ q ∈ eightTree3Wires6_14, orbitChoiceValid eightTree3Shape eightTree3Fix6 775 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast14 q h)

theorem eightTree3OrbitOK6 : ∀ q ∈ eightTree3Wires6, orbitChoiceValid eightTree3Shape eightTree3Fix6 775 q := by
  intro q h
  simp only [eightTree3Wires6, List.mem_append] at h
  rcases h with ((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h
  · exact ok6 q h
  · exact ok7 q h
  · exact ok8 q h
  · exact ok9 q h
  · exact ok10 q h
  · exact ok11 q h
  · exact ok12 q h
  · exact ok13 q h
  · exact ok14 q h

end UnionClosedBoundary.FiniteMask
