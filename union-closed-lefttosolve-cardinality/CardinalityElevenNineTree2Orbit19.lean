import CardinalityElevenNineTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ nineTree2Wires19_0, orbitChoiceSorted nineTree2Shape nineTree2Fix19 392 q := by decide +kernel
private theorem ok0 : ∀ q ∈ nineTree2Wires19_0, orbitChoiceValid nineTree2Shape nineTree2Fix19 392 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ nineTree2Wires19_1, orbitChoiceSorted nineTree2Shape nineTree2Fix19 392 q := by decide +kernel
private theorem ok1 : ∀ q ∈ nineTree2Wires19_1, orbitChoiceValid nineTree2Shape nineTree2Fix19 392 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem nineTree2OrbitOK19 : ∀ q ∈ nineTree2Wires19, orbitChoiceValid nineTree2Shape nineTree2Fix19 392 q := by
  intro q h
  simp only [nineTree2Wires19, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
