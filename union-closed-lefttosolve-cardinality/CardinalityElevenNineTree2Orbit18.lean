import CardinalityElevenNineTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ nineTree2Wires18_0, orbitChoiceSorted nineTree2Shape nineTree2Fix18 11 q := by decide +kernel
private theorem ok0 : ∀ q ∈ nineTree2Wires18_0, orbitChoiceValid nineTree2Shape nineTree2Fix18 11 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ nineTree2Wires18_1, orbitChoiceSorted nineTree2Shape nineTree2Fix18 11 q := by decide +kernel
private theorem ok1 : ∀ q ∈ nineTree2Wires18_1, orbitChoiceValid nineTree2Shape nineTree2Fix18 11 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem nineTree2OrbitOK18 : ∀ q ∈ nineTree2Wires18, orbitChoiceValid nineTree2Shape nineTree2Fix18 11 q := by
  intro q h
  simp only [nineTree2Wires18, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
