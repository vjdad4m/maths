import CardinalityElevenNineTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ nineTree2Wires17_0, orbitChoiceSorted nineTree2Shape nineTree2Fix17 25 q := by decide +kernel
private theorem ok0 : ∀ q ∈ nineTree2Wires17_0, orbitChoiceValid nineTree2Shape nineTree2Fix17 25 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ nineTree2Wires17_1, orbitChoiceSorted nineTree2Shape nineTree2Fix17 25 q := by decide +kernel
private theorem ok1 : ∀ q ∈ nineTree2Wires17_1, orbitChoiceValid nineTree2Shape nineTree2Fix17 25 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ nineTree2Wires17_2, orbitChoiceSorted nineTree2Shape nineTree2Fix17 25 q := by decide +kernel
private theorem ok2 : ∀ q ∈ nineTree2Wires17_2, orbitChoiceValid nineTree2Shape nineTree2Fix17 25 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)

theorem nineTree2OrbitOK17 : ∀ q ∈ nineTree2Wires17, orbitChoiceValid nineTree2Shape nineTree2Fix17 25 q := by
  intro q h
  simp only [nineTree2Wires17, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
