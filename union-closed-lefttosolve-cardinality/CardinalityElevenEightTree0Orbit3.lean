import CardinalityElevenEightTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree0Wires3_0, orbitChoiceSorted eightTree0Shape eightTree0Fix3 15 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree0Wires3_0, orbitChoiceValid eightTree0Shape eightTree0Fix3 15 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ eightTree0Wires3_1, orbitChoiceSorted eightTree0Shape eightTree0Fix3 15 q := by decide +kernel
private theorem ok1 : ∀ q ∈ eightTree0Wires3_1, orbitChoiceValid eightTree0Shape eightTree0Fix3 15 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ eightTree0Wires3_2, orbitChoiceSorted eightTree0Shape eightTree0Fix3 15 q := by decide +kernel
private theorem ok2 : ∀ q ∈ eightTree0Wires3_2, orbitChoiceValid eightTree0Shape eightTree0Fix3 15 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ eightTree0Wires3_3, orbitChoiceSorted eightTree0Shape eightTree0Fix3 15 q := by decide +kernel
private theorem ok3 : ∀ q ∈ eightTree0Wires3_3, orbitChoiceValid eightTree0Shape eightTree0Fix3 15 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ eightTree0Wires3_4, orbitChoiceSorted eightTree0Shape eightTree0Fix3 15 q := by decide +kernel
private theorem ok4 : ∀ q ∈ eightTree0Wires3_4, orbitChoiceValid eightTree0Shape eightTree0Fix3 15 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)
private theorem fast5 : ∀ q ∈ eightTree0Wires3_5, orbitChoiceSorted eightTree0Shape eightTree0Fix3 15 q := by decide +kernel
private theorem ok5 : ∀ q ∈ eightTree0Wires3_5, orbitChoiceValid eightTree0Shape eightTree0Fix3 15 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast5 q h)
private theorem fast6 : ∀ q ∈ eightTree0Wires3_6, orbitChoiceSorted eightTree0Shape eightTree0Fix3 15 q := by decide +kernel
private theorem ok6 : ∀ q ∈ eightTree0Wires3_6, orbitChoiceValid eightTree0Shape eightTree0Fix3 15 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast6 q h)
private theorem fast7 : ∀ q ∈ eightTree0Wires3_7, orbitChoiceSorted eightTree0Shape eightTree0Fix3 15 q := by decide +kernel
private theorem ok7 : ∀ q ∈ eightTree0Wires3_7, orbitChoiceValid eightTree0Shape eightTree0Fix3 15 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast7 q h)
private theorem fast8 : ∀ q ∈ eightTree0Wires3_8, orbitChoiceSorted eightTree0Shape eightTree0Fix3 15 q := by decide +kernel
private theorem ok8 : ∀ q ∈ eightTree0Wires3_8, orbitChoiceValid eightTree0Shape eightTree0Fix3 15 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast8 q h)
private theorem fast9 : ∀ q ∈ eightTree0Wires3_9, orbitChoiceSorted eightTree0Shape eightTree0Fix3 15 q := by decide +kernel
private theorem ok9 : ∀ q ∈ eightTree0Wires3_9, orbitChoiceValid eightTree0Shape eightTree0Fix3 15 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast9 q h)

theorem eightTree0OrbitOK3 : ∀ q ∈ eightTree0Wires3, orbitChoiceValid eightTree0Shape eightTree0Fix3 15 q := by
  intro q h
  simp only [eightTree0Wires3, List.mem_append] at h
  rcases h with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)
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

end UnionClosedBoundary.FiniteMask
