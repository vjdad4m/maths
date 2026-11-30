import CardinalityElevenSixTree17Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree17Wires28_0, orbitChoiceSorted sixTree17Shape sixTree17Fix28 261 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree17Wires28_0, orbitChoiceValid sixTree17Shape sixTree17Fix28 261 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sixTree17Wires28_1, orbitChoiceSorted sixTree17Shape sixTree17Fix28 261 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTree17Wires28_1, orbitChoiceValid sixTree17Shape sixTree17Fix28 261 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem sixTree17OrbitOK28 : ∀ q ∈ sixTree17Wires28, orbitChoiceValid sixTree17Shape sixTree17Fix28 261 q := by
  intro q h
  simp only [sixTree17Wires28, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
