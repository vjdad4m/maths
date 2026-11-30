import CardinalityElevenSixTree7Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree7Wires0_0, orbitChoiceSorted sixTree7Shape sixTree7Fix0 515 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree7Wires0_0, orbitChoiceValid sixTree7Shape sixTree7Fix0 515 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sixTree7Wires0_1, orbitChoiceSorted sixTree7Shape sixTree7Fix0 515 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTree7Wires0_1, orbitChoiceValid sixTree7Shape sixTree7Fix0 515 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sixTree7Wires0_2, orbitChoiceSorted sixTree7Shape sixTree7Fix0 515 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sixTree7Wires0_2, orbitChoiceValid sixTree7Shape sixTree7Fix0 515 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)

theorem sixTree7OrbitOK0 : ∀ q ∈ sixTree7Wires0, orbitChoiceValid sixTree7Shape sixTree7Fix0 515 q := by
  intro q h
  simp only [sixTree7Wires0, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
