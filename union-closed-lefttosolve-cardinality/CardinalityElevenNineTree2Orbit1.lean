import CardinalityElevenNineTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ nineTree2Wires1_0, orbitChoiceSorted nineTree2Shape nineTree2Fix1 7 q := by decide +kernel
private theorem ok0 : ∀ q ∈ nineTree2Wires1_0, orbitChoiceValid nineTree2Shape nineTree2Fix1 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ nineTree2Wires1_1, orbitChoiceSorted nineTree2Shape nineTree2Fix1 7 q := by decide +kernel
private theorem ok1 : ∀ q ∈ nineTree2Wires1_1, orbitChoiceValid nineTree2Shape nineTree2Fix1 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ nineTree2Wires1_2, orbitChoiceSorted nineTree2Shape nineTree2Fix1 7 q := by decide +kernel
private theorem ok2 : ∀ q ∈ nineTree2Wires1_2, orbitChoiceValid nineTree2Shape nineTree2Fix1 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ nineTree2Wires1_3, orbitChoiceSorted nineTree2Shape nineTree2Fix1 7 q := by decide +kernel
private theorem ok3 : ∀ q ∈ nineTree2Wires1_3, orbitChoiceValid nineTree2Shape nineTree2Fix1 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ nineTree2Wires1_4, orbitChoiceSorted nineTree2Shape nineTree2Fix1 7 q := by decide +kernel
private theorem ok4 : ∀ q ∈ nineTree2Wires1_4, orbitChoiceValid nineTree2Shape nineTree2Fix1 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)

theorem nineTree2OrbitOK1 : ∀ q ∈ nineTree2Wires1, orbitChoiceValid nineTree2Shape nineTree2Fix1 7 q := by
  intro q h
  simp only [nineTree2Wires1, List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h

end UnionClosedBoundary.FiniteMask
