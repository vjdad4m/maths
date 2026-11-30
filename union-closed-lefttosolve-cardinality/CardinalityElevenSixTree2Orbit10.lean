import CardinalityElevenSixTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree2Wires10_0, orbitChoiceSorted sixTree2Shape sixTree2Fix10 517 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree2Wires10_0, orbitChoiceValid sixTree2Shape sixTree2Fix10 517 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sixTree2Wires10_1, orbitChoiceSorted sixTree2Shape sixTree2Fix10 517 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTree2Wires10_1, orbitChoiceValid sixTree2Shape sixTree2Fix10 517 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sixTree2Wires10_2, orbitChoiceSorted sixTree2Shape sixTree2Fix10 517 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sixTree2Wires10_2, orbitChoiceValid sixTree2Shape sixTree2Fix10 517 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)

theorem sixTree2OrbitOK10 : ∀ q ∈ sixTree2Wires10, orbitChoiceValid sixTree2Shape sixTree2Fix10 517 q := by
  intro q h
  simp only [sixTree2Wires10, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
