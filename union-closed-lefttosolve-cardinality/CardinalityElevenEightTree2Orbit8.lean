import CardinalityElevenEightTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree2Wires8_0, orbitChoiceSorted eightTree2Shape eightTree2Fix8 391 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree2Wires8_0, orbitChoiceValid eightTree2Shape eightTree2Fix8 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ eightTree2Wires8_1, orbitChoiceSorted eightTree2Shape eightTree2Fix8 391 q := by decide +kernel
private theorem ok1 : ∀ q ∈ eightTree2Wires8_1, orbitChoiceValid eightTree2Shape eightTree2Fix8 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ eightTree2Wires8_2, orbitChoiceSorted eightTree2Shape eightTree2Fix8 391 q := by decide +kernel
private theorem ok2 : ∀ q ∈ eightTree2Wires8_2, orbitChoiceValid eightTree2Shape eightTree2Fix8 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ eightTree2Wires8_3, orbitChoiceSorted eightTree2Shape eightTree2Fix8 391 q := by decide +kernel
private theorem ok3 : ∀ q ∈ eightTree2Wires8_3, orbitChoiceValid eightTree2Shape eightTree2Fix8 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ eightTree2Wires8_4, orbitChoiceSorted eightTree2Shape eightTree2Fix8 391 q := by decide +kernel
private theorem ok4 : ∀ q ∈ eightTree2Wires8_4, orbitChoiceValid eightTree2Shape eightTree2Fix8 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)

theorem eightTree2OrbitOK8 : ∀ q ∈ eightTree2Wires8, orbitChoiceValid eightTree2Shape eightTree2Fix8 391 q := by
  intro q h
  simp only [eightTree2Wires8, List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h

end UnionClosedBoundary.FiniteMask
