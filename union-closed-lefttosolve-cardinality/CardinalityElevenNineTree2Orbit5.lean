import CardinalityElevenNineTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ nineTree2Wires5_0, orbitChoiceSorted nineTree2Shape nineTree2Fix5 263 q := by decide +kernel
private theorem ok0 : ∀ q ∈ nineTree2Wires5_0, orbitChoiceValid nineTree2Shape nineTree2Fix5 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ nineTree2Wires5_1, orbitChoiceSorted nineTree2Shape nineTree2Fix5 263 q := by decide +kernel
private theorem ok1 : ∀ q ∈ nineTree2Wires5_1, orbitChoiceValid nineTree2Shape nineTree2Fix5 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ nineTree2Wires5_2, orbitChoiceSorted nineTree2Shape nineTree2Fix5 263 q := by decide +kernel
private theorem ok2 : ∀ q ∈ nineTree2Wires5_2, orbitChoiceValid nineTree2Shape nineTree2Fix5 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ nineTree2Wires5_3, orbitChoiceSorted nineTree2Shape nineTree2Fix5 263 q := by decide +kernel
private theorem ok3 : ∀ q ∈ nineTree2Wires5_3, orbitChoiceValid nineTree2Shape nineTree2Fix5 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ nineTree2Wires5_4, orbitChoiceSorted nineTree2Shape nineTree2Fix5 263 q := by decide +kernel
private theorem ok4 : ∀ q ∈ nineTree2Wires5_4, orbitChoiceValid nineTree2Shape nineTree2Fix5 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)
private theorem fast5 : ∀ q ∈ nineTree2Wires5_5, orbitChoiceSorted nineTree2Shape nineTree2Fix5 263 q := by decide +kernel
private theorem ok5 : ∀ q ∈ nineTree2Wires5_5, orbitChoiceValid nineTree2Shape nineTree2Fix5 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast5 q h)
private theorem fast6 : ∀ q ∈ nineTree2Wires5_6, orbitChoiceSorted nineTree2Shape nineTree2Fix5 263 q := by decide +kernel
private theorem ok6 : ∀ q ∈ nineTree2Wires5_6, orbitChoiceValid nineTree2Shape nineTree2Fix5 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast6 q h)
private theorem fast7 : ∀ q ∈ nineTree2Wires5_7, orbitChoiceSorted nineTree2Shape nineTree2Fix5 263 q := by decide +kernel
private theorem ok7 : ∀ q ∈ nineTree2Wires5_7, orbitChoiceValid nineTree2Shape nineTree2Fix5 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast7 q h)
private theorem fast8 : ∀ q ∈ nineTree2Wires5_8, orbitChoiceSorted nineTree2Shape nineTree2Fix5 263 q := by decide +kernel
private theorem ok8 : ∀ q ∈ nineTree2Wires5_8, orbitChoiceValid nineTree2Shape nineTree2Fix5 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast8 q h)
private theorem fast9 : ∀ q ∈ nineTree2Wires5_9, orbitChoiceSorted nineTree2Shape nineTree2Fix5 263 q := by decide +kernel
private theorem ok9 : ∀ q ∈ nineTree2Wires5_9, orbitChoiceValid nineTree2Shape nineTree2Fix5 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast9 q h)

theorem nineTree2OrbitOK5 : ∀ q ∈ nineTree2Wires5, orbitChoiceValid nineTree2Shape nineTree2Fix5 263 q := by
  intro q h
  simp only [nineTree2Wires5, List.mem_append] at h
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
