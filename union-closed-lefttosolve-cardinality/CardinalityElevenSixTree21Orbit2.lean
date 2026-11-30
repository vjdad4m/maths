import CardinalityElevenSixTree21Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree21Wires2_0, orbitChoiceSorted sixTree21Shape sixTree21Fix2 577 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree21Wires2_0, orbitChoiceValid sixTree21Shape sixTree21Fix2 577 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sixTree21Wires2_1, orbitChoiceSorted sixTree21Shape sixTree21Fix2 577 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTree21Wires2_1, orbitChoiceValid sixTree21Shape sixTree21Fix2 577 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem sixTree21OrbitOK2 : ∀ q ∈ sixTree21Wires2, orbitChoiceValid sixTree21Shape sixTree21Fix2 577 q := by
  intro q h
  simp only [sixTree21Wires2, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
