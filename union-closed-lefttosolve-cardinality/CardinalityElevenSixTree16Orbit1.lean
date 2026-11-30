import CardinalityElevenSixTree16Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree16Wires1_0, orbitChoiceSorted sixTree16Shape sixTree16Fix1 161 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree16Wires1_0, orbitChoiceValid sixTree16Shape sixTree16Fix1 161 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sixTree16Wires1_1, orbitChoiceSorted sixTree16Shape sixTree16Fix1 161 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTree16Wires1_1, orbitChoiceValid sixTree16Shape sixTree16Fix1 161 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem sixTree16OrbitOK1 : ∀ q ∈ sixTree16Wires1, orbitChoiceValid sixTree16Shape sixTree16Fix1 161 q := by
  intro q h
  simp only [sixTree16Wires1, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
