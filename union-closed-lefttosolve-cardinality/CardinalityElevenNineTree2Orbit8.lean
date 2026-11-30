import CardinalityElevenNineTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ nineTree2Wires8_0, orbitChoiceSorted nineTree2Shape nineTree2Fix8 387 q := by decide +kernel
private theorem ok0 : ∀ q ∈ nineTree2Wires8_0, orbitChoiceValid nineTree2Shape nineTree2Fix8 387 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ nineTree2Wires8_1, orbitChoiceSorted nineTree2Shape nineTree2Fix8 387 q := by decide +kernel
private theorem ok1 : ∀ q ∈ nineTree2Wires8_1, orbitChoiceValid nineTree2Shape nineTree2Fix8 387 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ nineTree2Wires8_2, orbitChoiceSorted nineTree2Shape nineTree2Fix8 387 q := by decide +kernel
private theorem ok2 : ∀ q ∈ nineTree2Wires8_2, orbitChoiceValid nineTree2Shape nineTree2Fix8 387 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ nineTree2Wires8_3, orbitChoiceSorted nineTree2Shape nineTree2Fix8 387 q := by decide +kernel
private theorem ok3 : ∀ q ∈ nineTree2Wires8_3, orbitChoiceValid nineTree2Shape nineTree2Fix8 387 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ nineTree2Wires8_4, orbitChoiceSorted nineTree2Shape nineTree2Fix8 387 q := by decide +kernel
private theorem ok4 : ∀ q ∈ nineTree2Wires8_4, orbitChoiceValid nineTree2Shape nineTree2Fix8 387 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)
private theorem fast5 : ∀ q ∈ nineTree2Wires8_5, orbitChoiceSorted nineTree2Shape nineTree2Fix8 387 q := by decide +kernel
private theorem ok5 : ∀ q ∈ nineTree2Wires8_5, orbitChoiceValid nineTree2Shape nineTree2Fix8 387 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast5 q h)

theorem nineTree2OrbitOK8 : ∀ q ∈ nineTree2Wires8, orbitChoiceValid nineTree2Shape nineTree2Fix8 387 q := by
  intro q h
  simp only [nineTree2Wires8, List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h

end UnionClosedBoundary.FiniteMask
