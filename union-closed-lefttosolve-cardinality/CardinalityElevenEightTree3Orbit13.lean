import CardinalityElevenEightTree3Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree3Wires13_0, orbitChoiceSorted eightTree3Shape eightTree3Fix13 539 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree3Wires13_0, orbitChoiceValid eightTree3Shape eightTree3Fix13 539 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ eightTree3Wires13_1, orbitChoiceSorted eightTree3Shape eightTree3Fix13 539 q := by decide +kernel
private theorem ok1 : ∀ q ∈ eightTree3Wires13_1, orbitChoiceValid eightTree3Shape eightTree3Fix13 539 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ eightTree3Wires13_2, orbitChoiceSorted eightTree3Shape eightTree3Fix13 539 q := by decide +kernel
private theorem ok2 : ∀ q ∈ eightTree3Wires13_2, orbitChoiceValid eightTree3Shape eightTree3Fix13 539 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ eightTree3Wires13_3, orbitChoiceSorted eightTree3Shape eightTree3Fix13 539 q := by decide +kernel
private theorem ok3 : ∀ q ∈ eightTree3Wires13_3, orbitChoiceValid eightTree3Shape eightTree3Fix13 539 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ eightTree3Wires13_4, orbitChoiceSorted eightTree3Shape eightTree3Fix13 539 q := by decide +kernel
private theorem ok4 : ∀ q ∈ eightTree3Wires13_4, orbitChoiceValid eightTree3Shape eightTree3Fix13 539 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)
private theorem fast5 : ∀ q ∈ eightTree3Wires13_5, orbitChoiceSorted eightTree3Shape eightTree3Fix13 539 q := by decide +kernel
private theorem ok5 : ∀ q ∈ eightTree3Wires13_5, orbitChoiceValid eightTree3Shape eightTree3Fix13 539 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast5 q h)

theorem eightTree3OrbitOK13 : ∀ q ∈ eightTree3Wires13, orbitChoiceValid eightTree3Shape eightTree3Fix13 539 q := by
  intro q h
  simp only [eightTree3Wires13, List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h

end UnionClosedBoundary.FiniteMask
