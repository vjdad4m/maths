import CardinalityElevenEightTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree2Wires22_0, orbitChoiceSorted eightTree2Shape eightTree2Fix22 265 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree2Wires22_0, orbitChoiceValid eightTree2Shape eightTree2Fix22 265 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ eightTree2Wires22_1, orbitChoiceSorted eightTree2Shape eightTree2Fix22 265 q := by decide +kernel
private theorem ok1 : ∀ q ∈ eightTree2Wires22_1, orbitChoiceValid eightTree2Shape eightTree2Fix22 265 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem eightTree2OrbitOK22 : ∀ q ∈ eightTree2Wires22, orbitChoiceValid eightTree2Shape eightTree2Fix22 265 q := by
  intro q h
  simp only [eightTree2Wires22, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
