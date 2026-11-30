import CardinalityElevenSixTree10Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree10Wires0_0, orbitChoiceSorted sixTree10Shape sixTree10Fix0 67 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree10Wires0_0, orbitChoiceValid sixTree10Shape sixTree10Fix0 67 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sixTree10Wires0_1, orbitChoiceSorted sixTree10Shape sixTree10Fix0 67 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTree10Wires0_1, orbitChoiceValid sixTree10Shape sixTree10Fix0 67 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sixTree10Wires0_2, orbitChoiceSorted sixTree10Shape sixTree10Fix0 67 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sixTree10Wires0_2, orbitChoiceValid sixTree10Shape sixTree10Fix0 67 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)

theorem sixTree10OrbitOK0 : ∀ q ∈ sixTree10Wires0, orbitChoiceValid sixTree10Shape sixTree10Fix0 67 q := by
  intro q h
  simp only [sixTree10Wires0, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
